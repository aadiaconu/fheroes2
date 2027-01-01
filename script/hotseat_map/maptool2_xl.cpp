// Scratch tool: builds, checks and plays (AI only) the map. Not part of the game.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <unistd.h>
#include <functional>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <vector>

#include "ai_planner.h"
#include "army.h"
#include "artifact.h"
#include "castle.h"
#include "color.h"
#include "direction.h"
#include "editor_interface.h"
#include "game.h"
#include "game_interface.h"
#include "game_over.h"
#include "ground.h"
#include "heroes.h"
#include "image_tool.h"
#include "interface_gamearea.h"
#include "interface_status.h"
#include "kingdom.h"
#include "map_format_helper.h"
#include "map_format_info.h"
#include "map_object_info.h"
#include "map_random_generator_helper.h"
#include "maps.h"
#include "maps_fileinfo.h"
#include "maps_tiles.h"
#include "maps_tiles_helper.h"
#include "monster.h"
#include "mp2.h"
#include "players.h"
#include "race.h"
#include "resource.h"
#include "settings.h"
#include "ui_map_object.h"
#include "world.h"
#include "world_object_uid.h"

using OG = Maps::ObjectGroup;

namespace
{
    constexpr int W = 144;
    constexpr int N = W * W;
    const char * const mapPath = "maps/Sase_Coroane_XL.fh2m";

    std::mt19937 rng;
    int rnd( int a, int b ) { return a + static_cast<int>( rng() % static_cast<uint32_t>( b - a + 1 ) ); }
    int id( int x, int y ) { return y * W + x; }
    bool in( int x, int y ) { return x >= 0 && y >= 0 && x < W && y < W; }

    Maps::Map_Format::MapFormat mf;

    std::vector<char> occ, keep, wall, mz, road, top, act;
    std::vector<int> reg; // 0..5 homes, 6 west, 7 centre, 8 east
    struct Gate { int x, y; bool vertical; int level; };
    std::vector<Gate> gates;
    std::vector<int> mustReach; // tiles which must be reachable from a castle

    struct Home { int cx, cy, color; };
    const std::vector<Home> homes = { { 23, 27, 0 }, { 72, 26, 2 }, { 120, 27, 3 }, { 23, 118, 4 }, { 72, 119, 5 }, { 120, 118, 1 } };

    double wob( double t, double p ) { return 1.7 * std::sin( t * 0.21 + p ) + 1.0 * std::sin( t * 0.47 + 2 * p ); }
    std::vector<int> flatX; // columns with gates
    int flat( int t, const std::vector<int> & at ) { for ( const int a : at ) if ( std::abs( t - a ) <= 4 ) return a; return t; }
    int vx( int base, int y ) { y = flat( y, { 20, 127, 63, 82 } ); return base + static_cast<int>( std::lround( wob( y, base ) ) ); }
    int hy( int base, int x ) { x = flat( x, flatX ); return base + static_cast<int>( std::lround( wob( x, base ) ) ); }

    bool canPut( OG g, int i, int x, int y, bool wallOk = false )
    {
        const auto & info = Maps::getObjectInfo( g, i );
        for ( const auto & p : info.groundLevelParts ) {
            if ( !in( x + p.tileOffset.x, y + p.tileOffset.y ) ) return false;
        }
        for ( const auto & p : info.topLevelParts ) {
            const int a = x + p.tileOffset.x;
            const int b = y + p.tileOffset.y;
            if ( !in( a, b ) || act[id( a, b )] ) return false;
        }
        const bool isAct = MP2::isOffGameActionObject( info.objectType );
        if ( isAct && top[id( x, y )] ) return false;
        for ( const auto & o : Maps::getGroundLevelOccupiedTileOffset( info ) ) {
            const int t = id( x + o.x, y + o.y );
            if ( occ[t] || keep[t] || ( wall[t] && !wallOk ) ) return false;
        }
        return true;
    }

    uint32_t put( OG g, int i, int x, int y )
    {
        const auto & info = Maps::getObjectInfo( g, i );
        if ( !Maps::Random_Generator::putObjectOnMap( mf, world.getTile( x, y ), g, i ) ) {
            printf( "PUT FAILED %d %d at %d,%d\n", (int)g, i, x, y );
            fflush( stdout ); _exit( 1 );
        }
        for ( const auto & o : Maps::getGroundLevelOccupiedTileOffset( info ) ) occ[id( x + o.x, y + o.y )] = 1;
        for ( const auto & p : info.topLevelParts ) top[id( x + p.tileOffset.x, y + p.tileOffset.y )] = 1;
        if ( MP2::isOffGameActionObject( info.objectType ) ) act[id( x, y )] = 1;
        return Maps::getLastObjectUID();
    }

    void monster( int x, int y, int level, int count = 0, int fixed = 0 )
    {
        // level 1..4 are random monsters of that level, 5 is a pick of the strongest creatures
        const int type = fixed ? fixed : ( level == 1 ? Monster::RANDOM_MONSTER_LEVEL_1 : level == 2 ? Monster::RANDOM_MONSTER_LEVEL_2 : level == 3 ? Monster::RANDOM_MONSTER_LEVEL_3 : Monster::RANDOM_MONSTER_LEVEL_4 );
        const uint32_t uid = put( OG::MONSTERS, static_cast<int>( Monster( type ).GetSpriteIndex() ), x, y );
        mf.monsterMetadata[uid].count = count;
        if ( level == 5 && !fixed ) {
            mf.monsterMetadata[uid].selected = { Monster::GIANT, Monster::BONE_DRAGON, Monster::GREEN_DRAGON, Monster::RED_DRAGON, Monster::PHOENIX };
        }
        for ( int a = -1; a <= 1; ++a )
            for ( int b = -1; b <= 1; ++b )
                if ( in( x + a, y + b ) ) mz[id( x + a, y + b )] = 1;
    }

    // Distance over tiles which are free, do not belong to a wall and are not next to a monster.
    std::vector<int> flood( int start, bool crossGates )
    {
        std::vector<int> d( N, -1 );
        std::queue<int> q;
        d[start] = 0;
        q.push( start );
        while ( !q.empty() ) {
            const int t = q.front();
            q.pop();
            for ( int a = -1; a <= 1; ++a )
                for ( int b = -1; b <= 1; ++b ) {
                    const int x = t % W + a, y = t / W + b;
                    if ( !in( x, y ) ) continue;
                    const int n = id( x, y );
                    if ( d[n] >= 0 ) continue;
                    if ( occ[n] || wall[n] || ( mz[n] && !crossGates ) ) {
                        if ( mz[n] && !occ[n] && !wall[n] ) d[n] = d[t] + 1; // the edge of a guarded place
                        continue;
                    }
                    d[n] = d[t] + 1;
                    q.push( n );
                }
        }
        return d;
    }

    bool allReachable( int region, int start )
    {
        const auto d = flood( start, false );
        for ( const int t : mustReach )
            if ( reg[t] == region && d[t] < 0 ) return false;
        return true;
    }

    int startOf( int region )
    {
        if ( region < 6 ) return id( homes[region].cx, homes[region].cy + 3 );
        return region == 6 ? id( 21, 73 ) : region == 7 ? id( 72, 77 ) : id( 123, 73 );
    }

    void keepT( int x, int y )
    {
        if ( in( x, y ) && !occ[id( x, y )] && !wall[id( x, y )] ) keep[id( x, y )] = 1;
    }

    // Snapshot of the planning grids, used to undo an attempt before anything is put on the map.
    bool tryObject( OG g, int i, int region, double rmin, double rmax, int guard, int cx = -1, int cy = -1 )
    {
        if ( cx < 0 ) { cx = startOf( region ) % W; cy = startOf( region ) / W - ( region < 6 ? 3 : 0 ); }
        const auto & info = Maps::getObjectInfo( g, i );
        const auto off = Maps::getGroundLevelOccupiedTileOffset( info );
        const bool isAct = MP2::isOffGameActionObject( info.objectType );
        const bool pickup = ( g == OG::ADVENTURE_TREASURES || g == OG::ADVENTURE_ARTIFACTS );
        for ( int attempt = 0; attempt < 6000; ++attempt ) {
            const double ang = rnd( 0, 3599 ) * M_PI / 1800;
            const double r = rmin * 1.1 + ( rmax * 1.32 - rmin * 1.1 ) * std::sqrt( rnd( 0, 1000 ) / 1000.0 );
            const int x = cx + static_cast<int>( std::lround( r * std::cos( ang ) * ( region > 5 ? 1.35 : 1.0 ) ) );
            const int y = cy + static_cast<int>( std::lround( r * std::sin( ang ) ) );
            if ( !in( x, y ) || !in( x - 1, y + 3 ) || !in( x + 1, y - 2 ) || reg[id( x, y )] != region ) continue;
            if ( !canPut( g, i, x, y ) ) continue;
            bool ok = true;
            // Keep some air around the object.
            const int air = pickup ? 0 : 1;
            for ( const auto & o : off )
                for ( int a = -air; a <= air && ok; ++a )
                    for ( int b = -air; b <= air && ok; ++b ) {
                        if ( !in( x + o.x + a, y + o.y + b ) ) { ok = false; break; }
                        const int t = id( x + o.x + a, y + o.y + b );
                        if ( occ[t] || mz[t] || reg[t] != region ) ok = false;
                        if ( wall[t] && b >= 0 ) ok = false;
                    }
            if ( pickup && ( mz[id( x, y )] || top[id( x, y )] ) ) ok = false;
            if ( !ok ) continue;
            if ( isAct && !pickup ) {
                for ( int a = -1; a <= 1; ++a ) {
                    const int t = id( x + a, y + 1 );
                    if ( occ[t] || wall[t] || mz[t] || ( guard && ( keep[t] || top[t] ) ) ) ok = false;
                    if ( guard ) {
                        for ( int b = 0; b <= 2; ++b ) {
                            const int t2 = id( x + a, y + b );
                            if ( road[t2] ) ok = false;
                            if ( b == 2 && ( occ[t2] || wall[t2] ) ) ok = false;
                        }
                    }
                }
            }
            if ( !ok ) continue;
            const auto sOcc = occ; const auto sMz = mz; const auto sKeep = keep;
            for ( const auto & o : off ) occ[id( x + o.x, y + o.y )] = 1;
            if ( guard )
                for ( int a = -1; a <= 1; ++a )
                    for ( int b = 0; b <= 2; ++b ) mz[id( x + a, y + b )] = 1;
            const size_t before = mustReach.size();
            mustReach.push_back( guard ? id( x, y + 2 ) : id( x, y + 1 ) );
            const bool reach = allReachable( region, startOf( region ) );
            occ = sOcc; mz = sMz; keep = sKeep;
            if ( !reach ) { mustReach.resize( before ); continue; }
            put( g, i, x, y );
            if ( guard ) {
                monster( x, y + 1, guard );
                for ( int a = -1; a <= 1; ++a ) { keepT( x + a, y + 1 ); keepT( x + a, y + 2 ); }
            }
            else if ( !pickup ) {
                for ( int a = -1; a <= 1; ++a ) keepT( x + a, y + 1 );
            }
            else {
                keepT( x, y + 1 );
            }
            return true;
        }
        printf( "no place for group %d object %d in region %d\n", (int)g, i, region );
        return false;
    }

    void need( bool ok )
    {
        if ( !ok ) { printf( "RETRY\n" ); fflush( stdout ); _exit( 2 ); }
    }

    int treasure( int type ) { return type; }

    // Three rewards in a row behind a monster, closed from behind by trees.
    bool tryTrio( int region, double rmin, double rmax, int guard, const std::vector<std::pair<OG, int>> & items )
    {
        const int s = startOf( region );
        const int cx = s % W, cy = s / W;
        for ( int attempt = 0; attempt < 6000; ++attempt ) {
            const double ang = rnd( 0, 3599 ) * M_PI / 1800;
            const double r = rmin * 1.1 + ( rmax * 1.32 - rmin * 1.1 ) * std::sqrt( rnd( 0, 1000 ) / 1000.0 );
            const int x = cx + static_cast<int>( std::lround( r * std::cos( ang ) * ( region > 5 ? 1.35 : 1.0 ) ) );
            const int y = cy + static_cast<int>( std::lround( r * std::sin( ang ) ) );
            bool ok = true;
            for ( int a = -3; a <= 3 && ok; ++a )
                for ( int b = -4; b <= 2 && ok; ++b ) {
                    if ( !in( x + a, y + b ) ) { ok = false; break; }
                    const int t = id( x + a, y + b );
                    if ( reg[t] != region || mz[t] ) ok = false;
                    if ( b > -4 && std::abs( a ) < 3 && ( occ[t] || keep[t] || road[t] || top[t] ) ) ok = false;
                    if ( wall[t] && b > -2 ) ok = false;
                }
            if ( !ok || y < 5 ) continue;
            const auto sOcc = occ; const auto sMz = mz;
            for ( int a = -2; a <= 2; ++a )
                for ( int b = -3; b <= ( std::abs( a ) == 2 ? 0 : -1 ); ++b ) occ[id( x + a, y + b )] = 1;
            for ( int a = -1; a <= 1; ++a )
                for ( int b = -1; b <= 1; ++b ) mz[id( x + a, y + b )] = 1;
            const size_t before = mustReach.size();
            mustReach.push_back( id( x, y + 1 ) );
            const bool reach = allReachable( region, s );
            occ = sOcc; mz = sMz;
            if ( !reach ) { mustReach.resize( before ); continue; }
            for ( int k = 0; k < 3; ++k ) put( items[k].first, items[k].second, x - 1 + k, y - 1 );
            monster( x, y, guard );
            // Trees behind the rewards, small trees on the sides.
            const int tree = rnd( 0, 1 ) ? 2 : 3;
            if ( canPut( OG::LANDSCAPE_TREES, tree, x, y - 2, true ) ) put( OG::LANDSCAPE_TREES, tree, x, y - 2 );
            for ( int a = -2; a <= 2; ++a )
                for ( int b = -2; b <= ( std::abs( a ) == 2 ? 0 : -2 ); ++b )
                    for ( const int i : { rnd( 4, 5 ), 4, 5 } )
                        if ( canPut( OG::LANDSCAPE_TREES, i, x + a, y + b, true ) ) { put( OG::LANDSCAPE_TREES, i, x + a, y + b ); break; }
            for ( int a = -1; a <= 1; ++a )
                for ( int b = 0; b <= 1; ++b ) keepT( x + a, y + b );
            return true;
        }
        printf( "no place for a trio in region %d\n", region );
        return false;
    }

    void castle( int region, int x, int y, int color, bool isCastle )
    {
        const int basement = fheroes2::getTownBasementId( Maps::Ground::GRASS );
        put( OG::LANDSCAPE_TOWN_BASEMENTS, basement, x, y );
        const uint32_t uid = Maps::getLastObjectUID() - 1;
        Maps::setLastObjectUID( uid );
        put( OG::KINGDOM_TOWNS, isCastle ? 12 : 13, x, y );
        const uint32_t townUid = Maps::getLastObjectUID();
        const PlayerColor c = color < 0 ? PlayerColor::NONE : Color::IndexToColor( color );
        const int ci = Color::GetIndex( c );
        if ( color < 0 ) Maps::setDefaultCastleDefenderArmy( mf.castleMetadata[townUid] );
        Maps::setLastObjectUID( uid );
        Maps::Random_Generator::putObjectOnMap( mf, world.getTile( x - 1, y ), OG::LANDSCAPE_FLAGS, ci * 2 );
        Maps::setLastObjectUID( uid );
        Maps::Random_Generator::putObjectOnMap( mf, world.getTile( x + 1, y ), OG::LANDSCAPE_FLAGS, ci * 2 + 1 );
        for ( int a = -3; a <= 3; ++a )
            for ( int b = -4; b <= 3; ++b )
                if ( b > 0 || std::abs( a ) == 3 ) keepT( x + a, y + b );
        if ( color >= 0 ) {
            put( OG::KINGDOM_HEROES, color * 7 + 6, x, y + 1 );
            occ[id( x, y + 1 )] = 0;
            keep[id( x, y + 1 )] = 1;
        }
        (void)region;
    }

    void setRoad( int x, int y )
    {
        const int t = id( x, y );
        if ( road[t] ) return;
        road[t] = 1;
        keep[t] = 1;
        Maps::Random_Generator::forceTempRoadOnTile( mf, t );
    }

    // The cheapest way to an existing road, straight steps only so the road always looks connected.
    void roadFrom( int start )
    {
        std::vector<int> cost( N, 1 << 29 ), from( N, -1 );
        using P = std::pair<int, int>;
        std::priority_queue<P, std::vector<P>, std::greater<>> q;
        cost[start] = 0;
        q.push( { 0, start } );
        int goal = -1;
        while ( !q.empty() ) {
            const auto [c, t] = q.top();
            q.pop();
            if ( c > cost[t] ) continue;
            if ( road[t] && t != start ) { goal = t; break; }
            for ( int a = -1; a <= 1; ++a )
                for ( int b = -1; b <= 1; ++b ) {
                    if ( !a && !b ) continue;
                    const int x = t % W + a, y = t / W + b;
                    if ( !in( x, y ) ) continue;
                    const int n = id( x, y );
                    if ( occ[n] || wall[n] ) continue;
                    if ( t == start && ( b != 1 || a != 0 ) && mz[start] && act[start] ) continue;
                    const bool diag = a && b;
                    if ( diag && ( t == start || road[n] ) ) continue;
                    const int nc = c + ( diag ? 15 : 10 ) + ( mz[n] ? 200 : 0 ) + static_cast<int>( ( static_cast<uint32_t>( n ) * 2654435761U >> 28 ) % 6 );
                    if ( nc < cost[n] ) { cost[n] = nc; from[n] = t; q.push( { nc, n } ); }
                }
        }
        if ( goal < 0 ) { printf( "no road from %d,%d\n", start % W, start / W ); return; }
        for ( int t = goal; t != -1; t = from[t] )
            if ( !act[t] || mz[t] ) setRoad( t % W, t / W );
    }

    void carve( const Gate & g )
    {
        const int len = 4;
        for ( int a = -len; a <= len; ++a )
            for ( int b = g.vertical ? 0 : -1; b <= 1; ++b ) {
                const int x = g.vertical ? g.x + a : g.x + b;
                const int y = g.vertical ? g.y + b : g.y + a;
                wall[id( x, y )] = 0;
                keep[id( x, y )] = 1;
            }
    }

    // Uses the passability of the real game.
    std::vector<int> par;
    std::vector<int> walk( int start, const std::function<bool( int )> & stopAt )
    {
        par.assign( N, -1 );
        std::vector<int> d( N, -1 );
        std::queue<int> q;
        d[start] = 0;
        q.push( start );
        while ( !q.empty() ) {
            const int t = q.front();
            q.pop();
            if ( t != start && stopAt( t ) ) continue;
            for ( const int dir : Direction::allNeighboringDirections ) {
                if ( !Maps::isValidDirection( t, dir ) ) continue;
                const int n = Maps::GetDirectionIndex( t, dir );
                if ( d[n] >= 0 ) continue;
                if ( t != start && !world.getTile( t ).isPassableTo( dir ) ) continue;
                if ( !world.getTile( n ).isPassableFrom( Direction::Reflect( dir ) ) ) continue;
                d[n] = d[t] + 1;
                par[n] = t;
                q.push( n );
            }
        }
        return d;
    }

    bool stops( int t )
    {
        const auto type = world.getTile( t ).getMainObjectType();
        return mz[t] || ( MP2::isInGameActionObject( type ) && type != MP2::OBJ_HERO );
    }

    // Closes every way around the gates, as the real game sees it.
    void plug()
    {
        for ( int iter = 0; iter < 400; ++iter ) {
            world.updatePassabilities();
            int leaks = 0, did = 0;
            for ( int r = 0; r < 9; ++r ) {
                const int s = startOf( r );
                const auto d = walk( s, stops );
                int best = -1;
                for ( int t = 0; t < N; ++t )
                    if ( d[t] >= 0 && reg[t] != r && !wall[t] && !mz[t] && !keep[t] && ( best < 0 || d[t] < d[best] ) ) best = t;
                if ( best < 0 ) continue;
                ++leaks;
                int done = 0;
                for ( int u = best; u >= 0; u = par[u] ) {
                    if ( !wall[u] || keep[u] || act[u] ) continue;
                    const int x = u % W, y = u / W;
                    const bool edge = y == 0 || x == 0;
                    const OG g = edge ? OG::LANDSCAPE_ROCKS : OG::LANDSCAPE_TREES;
                    std::vector<int> options = edge ? std::vector<int>{ 2, 3, 4, 5, 6, 7 } : std::vector<int>{ 4, 5 };
                    std::shuffle( options.begin(), options.end(), rng );
                    for ( const int i : options ) {
                        const char so = occ[u];
                        occ[u] = 0;
                        const bool can = canPut( g, i, x, y, true );
                        occ[u] = so;
                        if ( can && Maps::Random_Generator::putObjectOnMap( mf, world.getTile( x, y ), g, i ) ) { occ[u] = 1; ++done; break; }
                    }
                }
                did += done;
                if ( !done ) { printf( "cannot plug %d -> %d,%d:", r, best % W, best / W ); int k = 0; for ( int u = best; u >= 0 && k < 9; u = par[u], ++k ) printf( " %d,%d%s%s", u % W, u / W, wall[u] ? "w" : "", keep[u] ? "k" : "" ); printf( "\n" ); need( false ); }
            }
            if ( !leaks ) { printf( "plugged after %d\n", iter ); return; }
            need( did > 0 && iter < 80 );
        }
        need( false );
    }

    int gen( const int seed )
    {
        rng.seed( static_cast<uint32_t>( seed ) );
        if ( !Interface::EditorInterface::Get().generateNewMap( W ) ) return 1;
        mf = {};
        mf.width = W;
        mf.tiles.resize( N );
        for ( int i = 0; i < N; ++i ) Maps::setTerrainOnTile( mf, i, Maps::Ground::GRASS );
        for ( auto * v : { &occ, &keep, &wall, &mz, &road, &top, &act } ) v->assign( N, 0 );
        reg.assign( N, -1 );

        const int g1 = rnd( 16, 30 ), g2 = rnd( 67, 77 ), g3 = rnd( 114, 127 );
        flatX = { g1, g2, g3 };
        for ( int y = 0; y < W; ++y )
            for ( int x = 0; x < W; ++x ) {
                const int a = hy( 52, x ), b = hy( 92, x );
                const int t = id( x, y );
                if ( y < a || y >= b ) {
                    const int l = vx( 48, y ), r = vx( 96, y );
                    reg[t] = ( y < a ? 0 : 3 ) + ( x < l ? 0 : x < r ? 1 : 2 );
                }
                else {
                    const int l = vx( 43, y ), r = vx( 101, y );
                    reg[t] = x < l ? 6 : x < r ? 7 : 8;
                }
                const int e = 1 + ( wob( x + y, 3 ) > 0.6 ? 1 : 0 );
                if ( x < e || y < e || x >= W - e || y >= W - e ) wall[t] = 1;
            }

        printf( "T0 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // A wall wherever two regions meet, so it never has holes.
        for ( int y = 0; y < W; ++y )
            for ( int x = 0; x < W; ++x )
                for ( int a = -2; a <= 2; ++a )
                    for ( int b = -2; b <= 2; ++b ) {
                        if ( ( std::abs( a ) == 2 || std::abs( b ) == 2 ) && a != 0 && b != 0 ) continue;
                        if ( in( x + a, y + b ) && reg[id( x + a, y + b )] != reg[id( x, y )] ) wall[id( x, y )] = 1;
                    }
        // Gates: homes to the middle band, neighbouring homes, and the band itself.
        for ( const int gx : { g1, g2, g3 } ) {
            gates.push_back( { gx, hy( 52, gx ), false, 3 } );
            const int bx = gx;
            gates.push_back( { bx, hy( 92, bx ), false, 3 } );
        }
        for ( const int gy : { 20, 127 } )
            for ( const int base : { 48, 96 } ) gates.push_back( { vx( base, gy ), gy, true, 4 } );
        for ( const int gy : { 63, 82 } )
            for ( const int base : { 43, 101 } ) gates.push_back( { vx( base, gy ), gy, true, 4 } );
        for ( const auto & g : gates ) carve( g );

        // Castles.
        for ( int h = 0; h < 6; ++h ) {
            castle( h, homes[h].cx, homes[h].cy, homes[h].color, true );
            setRoad( homes[h].cx, homes[h].cy + 1 );
            setRoad( homes[h].cx, homes[h].cy + 2 );
        }
        castle( 7, 72, 73, -1, true );
        {
            auto & meta = mf.castleMetadata[Maps::getLastObjectUID()];
            (void)meta;
        }
        for ( auto & [uid, meta] : mf.castleMetadata ) {
            if ( Maps::isDefaultCastleDefenderArmy( meta ) ) {
                // The crown castle in the middle of the map has a real garrison.
                meta.defenderMonsterType = { Monster::BLACK_DRAGON, Monster::TITAN, Monster::CRUSADER, Monster::POWER_LICH, Monster::GRAND_ELF };
                meta.defenderMonsterCount = { 4, 4, 14, 16, 40 };
                meta.customName = "Coroana";
            }
        }
        setRoad( 72, 74 );
        setRoad( 72, 75 );
        castle( 6, 21, 69, -1, false );
        setRoad( 21, 70 );
        setRoad( 21, 71 );
        castle( 8, 123, 69, -1, false );
        setRoad( 123, 70 );
        setRoad( 123, 71 );

        for ( const auto & g : gates ) {
            monster( g.x, g.y, g.level );
            for ( const int s : { -3, 3 } ) {
                const int t = g.vertical ? id( g.x + s, g.y ) : id( g.x, g.y + s );
                mustReach.push_back( t );
            }
        }

        printf( "T1 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // The vault: closed by a barrier, the tents which open it are in the west and in the east.
        const int vcx = 56, vcy = 72;
        for ( int a = -4; a <= 4; ++a )
            for ( int b = -4; b <= 3; ++b )
                if ( std::abs( a ) >= 3 || b <= -3 || b >= 2 ) wall[id( vcx + a, vcy + b )] = 1;
        for ( int a = -2; a <= 2; ++a )
            for ( int b = -2; b <= 1; ++b ) reg[id( vcx + a, vcy + b )] = 9;
        for ( int b = 2; b <= 4; ++b ) { wall[id( vcx, vcy + b )] = 0; keep[id( vcx, vcy + b )] = 1; }
        keep[id( vcx, vcy + 3 )] = 0;
        put( OG::ADVENTURE_MISCELLANEOUS, 51, vcx, vcy + 3 );
        mustReach.push_back( id( vcx, vcy + 4 ) );
        put( OG::ADVENTURE_ARTIFACTS, 94, vcx - 2, vcy - 2 );
        put( OG::ADVENTURE_ARTIFACTS, 94, vcx, vcy - 2 );
        put( OG::ADVENTURE_ARTIFACTS, 94, vcx + 2, vcy - 2 );
        put( OG::ADVENTURE_TREASURES, 9, vcx - 1, vcy - 2 );
        put( OG::ADVENTURE_TREASURES, 9, vcx + 1, vcy - 2 );
        put( OG::ADVENTURE_TREASURES, 9, vcx - 2, vcy - 1 );
        put( OG::ADVENTURE_TREASURES, 9, vcx + 2, vcy - 1 );
        put( OG::ADVENTURE_TREASURES, 7, vcx - 2, vcy );
        put( OG::ADVENTURE_TREASURES, 7, vcx + 2, vcy );
        monster( vcx, vcy, 5, 7, Monster::BLACK_DRAGON );

        const auto M = []( int res ) { return fheroes2::getMineObjectInfoId( res, Maps::Ground::GRASS ); };
        const OG mine = OG::ADVENTURE_MINES, dw = OG::ADVENTURE_DWELLINGS, pw = OG::ADVENTURE_POWER_UPS, ms = OG::ADVENTURE_MISCELLANEOUS, tr = OG::ADVENTURE_TREASURES,
                 ar = OG::ADVENTURE_ARTIFACTS;

        for ( int h = 0; h < 6; ++h ) {
            need( tryObject( mine, M( Resource::WOOD ), h, 6, 9, 0 ) );
            need( tryObject( mine, M( Resource::ORE ), h, 6, 9, 0 ) );
            need( tryObject( mine, M( Resource::GOLD ), h, 12, 19, 3 ) );
            need( tryObject( ms, 35 + ( h == 0 || h == 5 ? 0 : h == 1 || h == 4 ? 1 : 2 ), h, 13, 20, 4 ) ); // portals between opposite homes
            for ( const int r : { Resource::MERCURY, Resource::SULFUR, Resource::CRYSTAL, Resource::GEMS } ) need( tryObject( mine, M( r ), h, 8, 18, 2 ) );
            need( tryObject( ms, 4, h, 7, 18, 0 ) ); // windmill
            need( tryObject( ms, 24, h, 7, 18, 0 ) ); // water wheel
            need( tryTrio( h, 10, 19, 4, { { tr, 9 }, { ar, 94 }, { tr, 9 } } ) );
            need( tryTrio( h, 9, 19, 3, { { tr, 9 }, { ar, 93 }, { tr, 7 } } ) );
            need( tryTrio( h, 9, 19, 2, { { tr, 9 }, { ar, 92 }, { tr, 8 } } ) );
            need( tryTrio( h, 7, 19, 2, { { tr, 9 }, { ar, 92 }, { tr, 10 } } ) );
            need( tryObject( mine, M( Resource::GOLD ), h, 13, 19, 4 ) ); // a second, better guarded set
            need( tryObject( mine, M( Resource::WOOD ), h, 11, 19, 2 ) );
            need( tryObject( mine, M( Resource::ORE ), h, 11, 19, 2 ) );
            need( tryTrio( h, 10, 19, 3, { { tr, 9 }, { ar, 93 }, { tr, 9 } } ) );
            need( tryTrio( h, 9, 19, 2, { { tr, 8 }, { ar, 92 }, { tr, 9 } } ) );
            need( tryObject( dw, 3, h, 8, 19, 1 ) ); // watch tower
            need( tryObject( dw, 18, h, 8, 19, 1 ) ); // centaurs
            need( tryObject( pw, 7, h, 12, 19, 0 ) );
            need( tryObject( ms, 32, h, 8, 18, 0 ) ); // trading post
            need( tryObject( dw, 13, h, 6, 16, 0 ) ); // archers
            need( tryObject( dw, 15, h, 8, 18, 0 ) ); // dwarves
            need( tryObject( dw, 1, h, 9, 19, 2 ) ); // medusas
            need( tryObject( dw, 17, h, 9, 19, 1 ) ); // rogues and nomads
            need( tryObject( pw, 13, h, 7, 18, 1 ) ); // mercenary camp
            need( tryObject( pw, 10, h, 7, 18, 1 ) ); // fort
            need( tryObject( pw, 18, h, 7, 18, 1 ) ); // standing stones
            need( tryObject( pw, 12, h, 7, 18, 1 ) ); // witch doctor
            need( tryObject( pw, 11, h, 6, 18, 0 ) ); // gazebo
            need( tryObject( pw, 7, h, 5, 14, 0 ) ); // magic well
            need( tryObject( pw, 14, h, 6, 18, 0 ) );
            need( tryObject( pw, 15, h, 8, 18, 1 ) );
            need( tryObject( ms, 26, h, 6, 18, 0 ) ); // witch's hut
            need( tryObject( ms, 41, h, 6, 18, 0 ) ); // magic garden
            need( tryObject( ms, 9, h, 10, 19, 0 ) ); // obelisk
            need( tryObject( ms, 42, h, 10, 18, 0 ) ); // observation tower
        }
        printf( "T2 %.1f\n", clock() / 1e6 ); fflush( stdout );
        for ( const int w : { 6, 8 } ) {
            need( tryObject( mine, M( Resource::GOLD ), w, 5, 13, 4 ) );
            need( tryObject( dw, w == 6 ? 22 : 24, w, 5, 13, 3 ) ); // second altar
            need( tryObject( dw, 8, w, 5, 13, 2 ) ); // tree city
            need( tryObject( pw, 22, w, 4, 13, 3 ) ); // arena
            need( tryObject( ms, 59, w, 6, 13, 4 ) ); // tent with the password
            for ( const int r : { Resource::WOOD, Resource::ORE, Resource::MERCURY, Resource::SULFUR, Resource::CRYSTAL, Resource::GEMS } )
                need( tryObject( mine, M( r ), w, 4, 13, r == Resource::WOOD || r == Resource::ORE ? 1 : 3 ) );
            need( tryTrio( w, 5, 13, 4, { { tr, 9 }, { ar, 94 }, { tr, 9 } } ) );
            need( tryTrio( w, 5, 13, 3, { { tr, 7 }, { ar, 93 }, { tr, 9 } } ) );
            need( tryObject( mine, M( Resource::GOLD ), w, 7, 13, 4 ) );
            need( tryTrio( w, 5, 13, 3, { { tr, 9 }, { ar, 93 }, { tr, 8 } } ) );
            need( tryObject( ms, 4, w, 4, 13, 0 ) );
            need( tryObject( dw, w == 6 ? 21 : 23, w, 4, 13, 2 ) ); // summoning altar
            need( tryObject( pw, 20, w, 4, 13, 3 ) ); // tree of knowledge
            need( tryObject( pw, 16, w, 4, 13, 2 ) );
            need( tryObject( ms, 32, w, 4, 13, 0 ) ); // trading post
            need( tryObject( ms, 47, w, 4, 13, 0 ) ); // stables
            need( tryObject( ms, 9, w, 4, 13, 0 ) );
            need( tryObject( pw, 7, w, 4, 13, 0 ) );
        }
        need( tryObject( dw, 16, 7, 6, 16, 5 ) ); // dragon city
        need( tryObject( mine, M( Resource::GOLD ), 7, 7, 15, 4 ) );
        need( tryObject( mine, M( Resource::GOLD ), 7, 7, 15, 4 ) );
        need( tryObject( pw, 21, 7, 5, 15, 3 ) ); // xanadu
        for ( const int r : { Resource::MERCURY, Resource::SULFUR, Resource::CRYSTAL, Resource::GEMS } ) need( tryObject( mine, M( r ), 7, 5, 15, 3 ) );
        need( tryTrio( 7, 6, 15, 5, { { ar, 94 }, { tr, 7 }, { ar, 94 } } ) );
        need( tryTrio( 7, 6, 15, 4, { { ar, 93 }, { tr, 9 }, { ar, 93 } } ) );
        for ( const int r : { Resource::WOOD, Resource::ORE } ) need( tryObject( mine, M( r ), 7, 5, 15, 2 ) );
        need( tryTrio( 7, 6, 15, 4, { { tr, 9 }, { ar, 94 }, { tr, 9 } } ) );
        need( tryTrio( 7, 6, 15, 3, { { ar, 93 }, { tr, 9 }, { tr, 7 } } ) );
        need( tryObject( pw, 16, 7, 4, 15, 2 ) );
        need( tryObject( ms, 46, 7, 4, 15, 0 ) ); // alchemist's tower
        need( tryObject( ms, 2, 7, 4, 15, 0 ) ); // hill fort
        need( tryObject( ms, 40, 7, 4, 15, 0 ) ); // foundry
        need( tryObject( pw, 19, 7, 4, 15, 0 ) ); // temple
        need( tryObject( ms, 9, 7, 4, 15, 0 ) );
        need( tryObject( ms, 9, 7, 4, 15, 0 ) );
        need( tryObject( ms, 31, 7, 4, 15, 0 ) ); // sphinx
        for ( auto & [uid, sphinx] : mf.sphinxMetadata ) {
            sphinx.riddle = "Am radacini pe care nimeni nu le vede, sunt mai inalt decat copacii, urc mereu spre nori, dar nu cresc niciodata. Ce sunt?";
            sphinx.answers = { "munte", "muntele", "un munte", "mountain" };
            sphinx.resources = Funds( 10, 10, 10, 10, 10, 10, 10000 );
        }

        printf( "T3 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // Roads to the gates, then to the mines.
        for ( const auto & g : gates )
            for ( const int s : { -3, 3 } ) {
                const int t = g.vertical ? id( g.x + s, g.y ) : id( g.x, g.y + s );
                roadFrom( t );
            }
        for ( const auto & g : gates )
            for ( int s = -3; s <= 3; ++s )
                setRoad( g.vertical ? g.x + s : g.x, g.vertical ? g.y : g.y + s );
        for ( int t = 0; t < N; ++t ) {
            bool isMine = false;
            for ( const auto & o : mf.tiles[t].objects ) isMine |= ( o.group == mine );
            if ( isMine && !mz[t + W] ) roadFrom( t + W );
        }

        printf( "T4 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // The walls.
        std::vector<int> wl;
        for ( int t = 0; t < N; ++t )
            if ( wall[t] ) wl.push_back( t );
        const auto inWall = [&]( OG g, int i, int x, int y, double share ) {
            int n = 0, c = 0;
            for ( const auto & o : Maps::getGroundLevelOccupiedTileOffset( Maps::getObjectInfo( g, i ) ) ) {
                const int t = id( x + o.x, y + o.y );
                ++n;
                if ( wall[t] ) ++c;
                else if ( mz[t] ) return false;
            }
            return c >= share * n;
        };
        const auto safe = [&]( OG g, int i, int x, int y ) {
            // Never close the way to something important.
            bool touches = false;
            for ( const auto & o : Maps::getGroundLevelOccupiedTileOffset( Maps::getObjectInfo( g, i ) ) ) touches |= !wall[id( x + o.x, y + o.y )];
            if ( !touches ) return true;
            const auto s = occ;
            for ( const auto & o : Maps::getGroundLevelOccupiedTileOffset( Maps::getObjectInfo( g, i ) ) ) occ[id( x + o.x, y + o.y )] = 1;
            const int region = reg[id( x, y )];
            bool ok = true;
            for ( int r = 0; r < 9 && ok; ++r )
                if ( r == region || ( std::abs( r % 3 - region % 3 ) <= 1 ) ) ok = allReachable( r, startOf( r ) );
            occ = s;
            return ok;
        };
        for ( int pass = 0; pass < 4; ++pass ) {
            std::shuffle( wl.begin(), wl.end(), rng );
            for ( const int t : wl ) {
                if ( occ[t] ) continue;
                const int x = t % W, y = t / W;
                OG g = OG::LANDSCAPE_TREES;
                int i = rnd( 0, 3 );
                double share = 0.8;
                if ( pass == 0 ) {
                    if ( rnd( 0, 99 ) > 12 ) continue;
                    g = OG::LANDSCAPE_MOUNTAINS;
                    i = rnd( 6, 11 );
                    share = 0.65;
                }
                else if ( pass == 3 ) i = rnd( 4, 5 );
                if ( !canPut( g, i, x, y, true ) || !inWall( g, i, x, y, share ) ) continue;
                if ( pass < 3 && !safe( g, i, x, y ) ) continue;
                put( g, i, x, y );
            }
        }

        printf( "T5 %.1f\n", clock() / 1e6 ); fflush( stdout );
        plug();

        // Ultimate artifact near the middle castle.
        for ( int a = 0; a < 5000; ++a ) {
            const int x = rnd( 61, 85 ), y = rnd( 59, 86 );
            const int t = id( x, y );
            if ( reg[t] != 7 || occ[t] || keep[t] || wall[t] || mz[t] || top[t] || road[t] ) continue;
            const uint32_t uid = put( ar, 95, x, y );
            mf.artifactMetadata[uid].radius = 9;
            break;
        }

        printf( "T6 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // Free pickups.
        for ( int h = 0; h < 9; ++h ) {
            const bool home = h < 6;
            for ( const int r : { 0, 2, 0, 2, 0, 2, 1, 3, 4, 5, 6, 1, 3, 4, 5, 6 } ) need( tryObject( tr, r, h, 4, home ? 15 : 13, 0 ) );
            for ( int k = 0; k < ( home ? 18 : 14 ); ++k ) need( tryObject( tr, 8, h, 5, home ? 19 : 14, 0 ) );
            for ( int k = 0; k < ( home ? 10 : 8 ); ++k ) need( tryObject( tr, 9, h, 7, home ? 19 : 14, 0 ) );
            for ( int k = 0; k < 7; ++k ) need( tryObject( tr, 10, h, 6, home ? 19 : 14, 0 ) );
        }

        printf( "T7 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // Landscape: groves, hills, small lakes, flowers.
        for ( int k = 0; k < 760; ++k ) {
            const int cx = rnd( 3, W - 4 ), cy = rnd( 4, W - 4 );
            const int kind = rnd( 0, 9 );
            const int count = rnd( 2, 5 );
            for ( int j = 0; j < count; ++j ) {
                const int x = cx + rnd( -3, 3 ), y = cy + rnd( -2, 2 );
                OG g = OG::LANDSCAPE_TREES;
                int i = rnd( 0, 5 );
                if ( kind < 3 ) { g = OG::LANDSCAPE_MOUNTAINS; i = j < 2 ? rnd( 8, 11 ) : 0; if ( j >= 2 ) { g = OG::LANDSCAPE_TREES; i = rnd( 0, 5 ); } }
                else if ( kind == 3 && j == 0 ) { g = OG::LANDSCAPE_MISCELLANEOUS; i = rnd( 4, 6 ); }
                else if ( kind == 4 ) { g = OG::LANDSCAPE_MISCELLANEOUS; i = rnd( 7, 24 ); }
                else if ( kind == 5 ) { g = OG::LANDSCAPE_ROCKS; i = rnd( 0, 7 ); }
                if ( !in( x, y ) || !canPut( g, i, x, y ) ) continue;
                bool ok = true;
                for ( const auto & o : Maps::getGroundLevelOccupiedTileOffset( Maps::getObjectInfo( g, i ) ) )
                    if ( mz[id( x + o.x, y + o.y )] ) ok = false;
                if ( ok && safe( g, i, x, y ) ) put( g, i, x, y );
            }
        }

        printf( "T8 %.1f\n", clock() / 1e6 ); fflush( stdout );
        plug();
        Maps::updateAllRoads( mf );
        Maps::updatePlayerRelatedObjects( mf );
        Maps::updateMapPlayers( mf );

        mf.name = "Sase Coroane XL";
        mf.description = "Sase regate, o singura coroana. Sase castele pe o campie verde, fiecare cu toate minele sale, iar in mijloc castelul Coroana, pazit de dragoni si titani. "
                         "Portalurile leaga regatele opuse, iar comoara inchisa se deschide cu parola de la corturile din vest si est. Calculatoarele primesc ajutor in fiecare saptamana.";
        mf.difficulty = 2;
        mf.mainLanguage = fheroes2::SupportedLanguage::English;
        mf.rumors = { "Cortul care stie parola comorii e pazit, unul in vest si unul in est.", "Cine tine castelul Coroana tine toata campia.",
                      "Portalurile duc in regatul din coltul opus. Si drumul merge in ambele sensuri.", "In comoara din centru dorm sapte dragoni negri." };
        Maps::Map_Format::DailyEvent ev;
        ev.computerPlayerColors = 63;
        ev.humanPlayerColors = 0;
        ev.firstOccurrenceDay = 8;
        ev.repeatPeriodInDays = 7;
        ev.resources = Funds( 5, 2, 5, 2, 2, 2, 3000 );
        mf.dailyEvents.push_back( ev );
        Maps::Map_Format::DailyEvent hi;
        hi.message = "Bine ati venit in tinutul celor Sase Coroane! Patru regate sunt conduse de calculator si se intaresc in fiecare saptamana. Cuceriti minele repede si nu lasati granitele fara aparare.";
        hi.humanPlayerColors = 63;
        hi.firstOccurrenceDay = 1;
        mf.dailyEvents.push_back( hi );

        if ( !Maps::Map_Format::saveMap( mapPath, mf ) ) { printf( "SAVE FAILED\n" ); return 1; }
        printf( "saved seed %d\n", seed );
        return 0;
    }

    bool load( bool play )
    {
        Settings & conf = Settings::Get();
        Maps::Map_Format::BaseMapFormat base;
        if ( !Maps::Map_Format::loadBaseMap( mapPath, base ) ) return false;
        Maps::FileInfo fi;
        if ( !fi.loadResurrectionMap( base, mapPath ) ) return false;
        conf.setCurrentMapInfo( fi );
        conf.SetGameType( Game::TYPE_HOTSEAT );
        Players & players = conf.GetPlayers();
        players.Init( fi );
        for ( Player * p : players.getVector() ) p->SetControl( !play && p->GetColor() == PlayerColor::BLUE || ( !play && p->GetColor() == PlayerColor::GREEN ) ? CONTROL_HUMAN : CONTROL_AI );
        players.SetStartGame();
        if ( !world.loadResurrectionMap( mapPath ) ) return false;
        if ( false )
            for ( Player * p : players.getVector() )
                if ( p->isControlHuman() ) p->setAIAutoControlMode( true );
        return true;
    }

    void image( const char * file )
    {
        auto & ga = Interface::AdventureMap::Get().getGameArea();
        ga.generate( { W * 32, W * 32 }, true );
        fheroes2::Image img;
        img._disableTransformLayer();
        img.resize( W * 32, W * 32 );
        ga.SetCenter( { W / 2, W / 2 } );
        ga.Redraw( img, Interface::LEVEL_ALL & ~Interface::LEVEL_FOG );
        printf( "image %d\n", fheroes2::Save( img, file ) );
    }

    int check()
    {
        int bad = 0, notGrass = 0;
        std::map<std::string, int> count;
        std::map<int, int> mines;
        for ( int t = 0; t < N; ++t ) {
            const auto & tile = world.getTile( t );
            if ( tile.GetGround() != Maps::Ground::GRASS ) ++notGrass;
            const auto type = tile.getMainObjectType();
            if ( MP2::isOffGameActionObject( type ) ) ++count[MP2::StringObject( type )];
            if ( type == MP2::OBJ_MINE || type == MP2::OBJ_SAWMILL || type == MP2::OBJ_ALCHEMIST_LAB ) {
                const auto res = Maps::getDailyIncomeObjectResources( tile );
                ++mines[res.GetValidItems()];
                if ( res.GetValidItems() == 0 ) ++bad;
            }
        }
        for ( const auto & [k, v] : count ) printf( "%s %d; ", k.c_str(), v );
        printf( "\nmines:" );
        for ( const auto & [k, v] : mines ) printf( " res%d=%d", k, v );
        printf( "\nnot grass: %d, mines without resource: %d\n", notGrass, bad );

        const auto isGuarded = []( int t ) { return Maps::isTileUnderProtection( t ); };
        const auto isAct = []( int t ) { return MP2::isInGameActionObject( world.getTile( t ).getMainObjectType() ) && world.getTile( t ).getMainObjectType() != MP2::OBJ_HERO; };
        for ( const auto & h : homes ) {
            const auto d = walk( id( h.cx, h.cy + 2 ), [&]( int t ) { return isAct( t ) || isGuarded( t ); } );
            int leak = 0, free = 0, act2 = 0;
            for ( int t = 0; t < N; ++t ) {
                if ( d[t] < 0 ) continue;
                ++free;
                if ( isAct( t ) ) ++act2;
                for ( const auto & o : homes )
                    if ( &o != &h && t == id( o.cx, o.cy + 2 ) ) ++leak;
                if ( std::abs( t % W - h.cx ) > 33 || std::abs( t / W - h.cy ) > 33 ) {
                    if ( !leak ) { printf( "  leak path:" ); int k = 0; for ( int u = t; u >= 0 && k < 14; u = par[u], ++k ) printf( " %d,%d", u % W, u / W ); printf( "\n" ); }
                    ++leak;
                }
            }
            int freeArt = 0;
            for ( int t = 0; t < N; ++t )
                if ( d[t] >= 0 && world.getTile( t ).getMainObjectType() == MP2::OBJ_ARTIFACT ) { ++freeArt; printf( "  free artifact at %d,%d from %d,%d\n", t % W, t / W, par[t] % W, par[t] / W ); if ( freeArt < 4 ) for ( int u = t, k = 0; u >= 0 && k < 5; u = par[u], ++k ) printf( "   %d,%d pass %x %s\n", u % W, u / W, world.getTile( u ).GetPassable(), MP2::StringObject( world.getTile( u ).getMainObjectType() ) ); }
            const auto full = walk( id( h.cx, h.cy + 2 ), [&]( int t ) { return isAct( t ) && world.getTile( t ).getMainObjectType() != MP2::OBJ_MONSTER && world.getTile( t ).getMainObjectType() != MP2::OBJ_BARRIER && !MP2::isPickupObject( world.getTile( t ).getMainObjectType() ); } );
            int unreachable = 0;
            for ( int t = 0; t < N; ++t )
                if ( isAct( t ) && full[t] < 0 ) {
                    ++unreachable;
                    printf( "  unreachable %s at %d,%d\n", MP2::StringObject( world.getTile( t ).getMainObjectType() ), t % W, t / W );
                }
            printf( "home %d,%d: free tiles %d, free objects %d, leak %d, unreachable %d\n", h.cx, h.cy, free, act2, leak, unreachable );
            bad += leak + unreachable + freeArt;
        }
        return bad || notGrass ? 3 : 0;
    }

    void stats()
    {
        printf( "day %u\n", world.CountDay() );
        for ( const Player * p : Settings::Get().GetPlayers().getVector() ) {
            const Kingdom & k = world.GetKingdom( p->GetColor() );
            double str = 0;
            int lvl = 0;
            for ( const Heroes * h : k.GetHeroes() ) { str += h->GetArmy().GetStrength(); lvl = std::max( lvl, h->GetLevel() ); }
            const Funds inc = k.GetIncome();
            printf( "  %-7s %-11s castles %zu heroes %zu best level %d army %.0f mines w%u o%u m%u s%u c%u g%u gold%u funds %s income %s\n", Color::String( p->GetColor() ).c_str(), Race::String( k.GetRace() ),
                    k.GetCastles().size(), k.GetHeroes().size(), lvl, str, world.CountCapturedMines( Resource::WOOD, p->GetColor() ), world.CountCapturedMines( Resource::ORE, p->GetColor() ),
                    world.CountCapturedMines( Resource::MERCURY, p->GetColor() ), world.CountCapturedMines( Resource::SULFUR, p->GetColor() ), world.CountCapturedMines( Resource::CRYSTAL, p->GetColor() ),
                    world.CountCapturedMines( Resource::GEMS, p->GetColor() ), world.CountCapturedMines( Resource::GOLD, p->GetColor() ), k.GetFunds().String().c_str(), inc.String().c_str() );
        }
        fflush( stdout );
    }

    int play( int days )
    {
        Settings & conf = Settings::Get();
        conf.SetAIMoveSpeed( 0 );
        GameOver::Result::Get().Reset();
        Interface::AdventureMap::Get().reset();
        for ( const Player * p : conf.GetPlayers().getVector() ) world.ClearFog( p->GetColor() );
        for ( int d = 0; d < days; ++d ) {
            world.NewDay();
            for ( const Player * p : conf.GetPlayers().getVector() ) {
                Kingdom & k = world.GetKingdom( p->GetColor() );
                if ( !k.isPlay() ) continue;
                conf.SetCurrentColor( p->GetColor() );
                k.ActionNewDayResourceUpdate( nullptr );
                k.ActionBeforeTurn();
                AI::Planner::Get().KingdomTurn( k );
            }
            conf.SetCurrentColor( PlayerColor::NONE );
            if ( d + 1 == 7 || ( d + 1 ) % 28 == 0 || d + 1 == days ) stats();
        }
        return 0;
    }
}

int mapToolRun( const char * mode )
{
    const std::string m( mode );
    const char * a = getenv( "ARG" );
    const int arg = a ? atoi( a ) : 0;
    if ( m == "gen" ) return gen( arg );
    if ( !load( m == "play" ) ) { printf( "LOAD FAILED\n" ); return 1; }
    if ( m == "image" ) { image( "map.png" ); return 0; }
    if ( m == "check" ) return check();
    if ( m == "play" ) return play( arg );
    return 1;
}
