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
#include "spell.h"
#include "ui_map_object.h"
#include "world.h"
#include "world_object_uid.h"

using OG = Maps::ObjectGroup;

namespace
{
    constexpr int W = 144;
    constexpr int N = W * W;
    const int V = getenv( "MAPV" ) ? atoi( getenv( "MAPV" ) ) : 1; // 1: Insula Dragonilor, 2: Doua Lacuri
    const std::string mapPath = V == 1 ? "maps/Insula_Dragonilor.fh2m" : "maps/Doua_Lacuri.fh2m";

    std::mt19937 rng;
    int rnd( int a, int b ) { return a + static_cast<int>( rng() % static_cast<uint32_t>( b - a + 1 ) ); }
    int id( int x, int y ) { return y * W + x; }
    bool in( int x, int y ) { return x >= 0 && y >= 0 && x < W && y < W; }

    Maps::Map_Format::MapFormat mf;

    std::vector<char> occ, keep, wall, mz, road, top, act;
    std::vector<int> reg; // 0..5 homes, 6..8 neutral lands, 9 vault, 10 water, 11.. islands
    struct Gate { int x, y; bool vertical; int level; int a, b; }; // a is the region to the left or above
    std::vector<Gate> gates;
    std::vector<int> mustReach; // tiles which must be reachable from a castle

    struct Home { int cx, cy, color; };
    const std::vector<Home> homes = V == 1 ? std::vector<Home>{ { 22, 36, 0 }, { 72, 14, 2 }, { 122, 36, 3 }, { 22, 108, 4 }, { 72, 131, 5 }, { 122, 108, 1 } }
                                           : std::vector<Home>{ { 24, 25, 0 }, { 24, 73, 2 }, { 120, 25, 3 }, { 24, 119, 4 }, { 120, 73, 5 }, { 120, 119, 1 } };
    // Neutral castles or towns of the lands 6, 7 and 8.
    const std::vector<Home> towns = V == 1 ? std::vector<Home>{ { 36, 71, -1 }, { 89, 40, -1 }, { 89, 104, -1 } } : std::vector<Home>{ { 72, 39, -1 }, { 72, 67, -1 }, { 72, 105, -1 } };
    struct Island { int x, y; double rx, ry; };
    const std::vector<Island> islands = V == 1 ? std::vector<Island>{ { 72, 72, 8.4, 7.4 }, { 72, 55, 4.8, 4.3 }, { 88, 66, 4.6, 4.4 }, { 81, 86, 4.8, 4.4 }, { 63, 86, 4.8, 4.4 }, { 56, 66, 4.6, 4.4 } }
                                               : std::vector<Island>{ { 63, 18, 4.9, 4.5 }, { 81, 18, 4.9, 4.5 }, { 63, 125, 4.9, 4.5 }, { 81, 125, 4.9, 4.5 } };
    std::set<uint32_t> owned; // heroes of the players
    std::vector<std::vector<int>> tilesOf; // tiles of every region, the nearest to its start first

    double wob( double t, double p ) { return 1.7 * std::sin( t * 0.21 + p ) + 1.0 * std::sin( t * 0.47 + 2 * p ); }

    int regionAt( int x, int y )
    {
        const double dx = x - 72, dy = y - 72;
        for ( size_t k = 0; k < islands.size(); ++k ) {
            const double a = ( x - islands[k].x ) / islands[k].rx, b = ( y - islands[k].y ) / islands[k].ry;
            if ( a * a + b * b < 1 ) return 11 + static_cast<int>( k );
        }
        if ( V == 1 ) {
            const double ang = std::atan2( dy, dx ), r = std::hypot( dx, dy );
            if ( r < 25.5 + 0.9 * std::sin( 5 * ang + 1 ) ) return 10;
            const double slope = 0.667 * std::abs( dy ) + 0.6 * wob( y, 2 );
            if ( r < 46.5 + 1.1 * std::sin( 7 * ang ) ) {
                if ( dy < 0 ) return dx < -slope ? 6 : 7;
                return dx < -slope ? 6 : 8;
            }
            if ( std::abs( dx ) < slope ) return dy < 0 ? 1 : 4;
            const double mid = 72 + 0.6 * wob( x, 1 );
            return ( y < mid ? 0 : 3 ) + ( dx < 0 ? 0 : 2 );
        }
        for ( const int cy : { 18, 125 } ) {
            const double a = dx / 17.5, b = ( y - cy ) / ( 11.5 + 0.7 * std::sin( x * 0.5 ) );
            if ( a * a + b * b < 1 ) return 10;
        }
        const int row = y < 48 + wob( x, 1 ) ? 0 : y < 96 + wob( x, 4 ) ? 1 : 2;
        if ( x < 47 + wob( y, 2 ) ) return row == 0 ? 0 : row == 1 ? 1 : 3;
        if ( x >= 97 + wob( y, 5 ) ) return row == 0 ? 2 : row == 1 ? 4 : 5;
        return 6 + row;
    }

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
        if ( region < 9 ) return id( towns[region - 6].cx, towns[region - 6].cy + 4 );
        const Island & i = islands[region - 11];
        return id( i.x, i.y + static_cast<int>( i.ry ) - 1 );
    }

    // A random tile of the region; rmin and rmax are measured so that 19 (home) or 14 covers the whole region whatever its shape.
    int pick( int region, double rmin, double rmax )
    {
        const auto & l = tilesOf[region];
        const double full = region < 6 ? 19 : 14;
        const double lo = std::min( 0.9, rmin * rmin / full / full ), hi = std::min( 1.0, rmax * rmax / full / full );
        const int a = region > 10 ? 0 : static_cast<int>( lo * l.size() ), b = region > 10 ? static_cast<int>( l.size() ) : static_cast<int>( hi * l.size() );
        return l[rnd( a, std::max( a, b - 1 ) )];
    }

    void keepT( int x, int y )
    {
        if ( in( x, y ) && !occ[id( x, y )] && !wall[id( x, y )] ) keep[id( x, y )] = 1;
    }

    // Snapshot of the planning grids, used to undo an attempt before anything is put on the map.
    bool tryObject( OG g, int i, int region, double rmin, double rmax, int guard )
    {
        const auto & info = Maps::getObjectInfo( g, i );
        const auto off = Maps::getGroundLevelOccupiedTileOffset( info );
        const bool isAct = MP2::isOffGameActionObject( info.objectType );
        const bool pickup = ( g == OG::ADVENTURE_TREASURES || g == OG::ADVENTURE_ARTIFACTS );
        for ( int attempt = 0; attempt < 6000; ++attempt ) {
            const int pt = pick( region, rmin, rmax );
            const int x = pt % W, y = pt / W;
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

    // Artifacts of the map. Every pool is shuffled and used up before anything repeats.
    enum Pool { TRE, MIN, MAJ, ISL };
    std::vector<int> pools[4];
    const std::vector<int> poolContent[4] = {
        { Artifact::MEDAL_VALOR, Artifact::MEDAL_COURAGE, Artifact::MEDAL_HONOR, Artifact::MEDAL_DISTINCTION, Artifact::THUNDER_MACE, Artifact::ARMORED_GAUNTLETS, Artifact::DEFENDER_HELM,
          Artifact::GIANT_FLAIL, Artifact::RABBIT_FOOT, Artifact::GOLDEN_HORSESHOE, Artifact::GAMBLER_LUCKY_COIN, Artifact::FOUR_LEAF_CLOVER, Artifact::ENCHANTED_HOURGLASS, Artifact::ICE_CLOAK,
          Artifact::FIRE_CLOAK, Artifact::LIGHTNING_HELM, Artifact::GOLDEN_BOW, Artifact::TELESCOPE, Artifact::STATESMAN_QUILL, Artifact::PENDANT_FREE_WILL, Artifact::PENDANT_LIFE,
          Artifact::SNAKE_RING },
        { Artifact::CASTER_BRACELET, Artifact::MAGE_RING, Artifact::STEALTH_SHIELD, Artifact::POWER_AXE, Artifact::MINOR_SCROLL, Artifact::ENDLESS_PURSE_GOLD, Artifact::SKULLCAP,
          Artifact::EVERCOLD_ICICLE, Artifact::EVERHOT_LAVA_ROCK, Artifact::LIGHTNING_ROD, Artifact::ANKH, Artifact::BOOK_ELEMENTS, Artifact::ELEMENTAL_RING, Artifact::POWER_RING,
          Artifact::AMMO_CART, Artifact::ENDLESS_CORD_WOOD, Artifact::ENDLESS_CART_ORE, Artifact::SPIKED_HELM, Artifact::WHITE_PEARL, Artifact::GOLD_WATCH, Artifact::SAILORS_ASTROLABE_MOBILITY,
          Artifact::HEART_FIRE, Artifact::HEART_ICE, Artifact::MASTHEAD, Artifact::BROACH_SHIELDING },
        { Artifact::WITCHES_BROACH, Artifact::MAJOR_SCROLL, Artifact::SUPERIOR_SCROLL, Artifact::DRAGON_SWORD, Artifact::DIVINE_BREASTPLATE, Artifact::SPIKED_SHIELD, Artifact::BLACK_PEARL,
          Artifact::TRAVELER_BOOTS_MOBILITY, Artifact::WIZARD_HAT, Artifact::ENDLESS_BAG_GOLD, Artifact::BALLISTA, Artifact::HOLY_HAMMER, Artifact::SWORD_BREAKER, Artifact::ENDLESS_POUCH_SULFUR,
          Artifact::ENDLESS_VIAL_MERCURY, Artifact::ENDLESS_POUCH_GEMS, Artifact::ENDLESS_POUCH_CRYSTAL, Artifact::ENDLESS_SACK_GOLD },
        { Artifact::STAFF_WIZARDRY, Artifact::TRUE_COMPASS_MOBILITY, Artifact::CRYSTAL_BALL, Artifact::LEGENDARY_SCEPTER, Artifact::ARCANE_NECKLACE, Artifact::NOMAD_BOOTS_MOBILITY,
          Artifact::FOREMOST_SCROLL } };
    const std::vector<int> spellPool = { Spell::MASSHASTE, Spell::CHAINLIGHTNING, Spell::MASSBLESS, Spell::TELEPORT, Spell::RESURRECT, Spell::MIRRORIMAGE, Spell::BLIND, Spell::TOWNPORTAL, Spell::MASSSHIELD };
    std::vector<int> spellBag;

    int draw( std::vector<int> & bag, const std::vector<int> & content )
    {
        if ( bag.empty() ) { bag = content; std::shuffle( bag.begin(), bag.end(), rng ); }
        const int v = bag.back();
        bag.pop_back();
        return v;
    }

    std::pair<OG, int> fixedArt( int artifact )
    {
        const auto & all = Maps::getObjectsByGroup( OG::ADVENTURE_ARTIFACTS );
        for ( size_t i = 0; i < 92 && i < all.size(); ++i )
            if ( all[i].objectType == MP2::OBJ_ARTIFACT && static_cast<int>( all[i].metadata[0] ) == artifact ) return { OG::ADVENTURE_ARTIFACTS, static_cast<int>( i ) };
        printf( "NO ARTIFACT %d\n", artifact );
        _exit( 1 );
    }
    std::pair<OG, int> art( Pool p ) { return fixedArt( draw( pools[p], poolContent[p] ) ); }
    std::pair<OG, int> scroll() { return fixedArt( Artifact::SPELL_SCROLL ); }

    void putItem( OG g, int i, int x, int y )
    {
        const uint32_t uid = put( g, i, x, y );
        if ( g == OG::ADVENTURE_ARTIFACTS && static_cast<int>( Maps::getObjectInfo( g, i ).metadata[0] ) == Artifact::SPELL_SCROLL ) mf.artifactMetadata[uid].selected = { draw( spellBag, spellPool ) };
    }

    // A good, not overpowered hero waiting in a prison.
    struct Captive { int race; std::vector<std::pair<int, int>> army; std::vector<std::pair<int, int>> skills; };
    const std::vector<Captive> captives = {
        { Race::KNGT, { { Monster::RANGER, 18 }, { Monster::VETERAN_PIKEMAN, 14 }, { Monster::SWORDSMAN, 10 }, { Monster::CAVALRY, 5 } }, { { 7, 2 }, { 11, 1 }, { 3, 2 }, { 14, 1 } } },
        { Race::BARB, { { Monster::ORC_CHIEF, 18 }, { Monster::WOLF, 16 }, { Monster::OGRE, 11 }, { Monster::TROLL, 6 } }, { { 1, 2 }, { 3, 2 }, { 11, 1 }, { 2, 1 } } },
        { Race::SORC, { { Monster::DWARF, 20 }, { Monster::ELF, 16 }, { Monster::DRUID, 9 }, { Monster::UNICORN, 4 } }, { { 8, 2 }, { 10, 2 }, { 6, 1 }, { 2, 1 } } },
        { Race::WRLK, { { Monster::GARGOYLE, 18 }, { Monster::GRIFFIN, 14 }, { Monster::MINOTAUR, 8 }, { Monster::HYDRA, 3 } }, { { 8, 2 }, { 4, 2 }, { 1, 1 }, { 2, 1 } } },
        { Race::WZRD, { { Monster::BOAR, 16 }, { Monster::IRON_GOLEM, 12 }, { Monster::ROC, 7 }, { Monster::MAGE, 6 } }, { { 8, 2 }, { 9, 2 }, { 3, 1 }, { 10, 1 } } },
        { Race::NECR, { { Monster::MUTANT_ZOMBIE, 18 }, { Monster::MUMMY, 13 }, { Monster::VAMPIRE, 7 }, { Monster::LICH, 5 } }, { { 13, 1 }, { 8, 2 }, { 9, 1 }, { 3, 2 } } } };

    bool tryJail( int region, double rmin, double rmax, int guard, int who, bool better )
    {
        if ( !tryObject( OG::ADVENTURE_MISCELLANEOUS, 48, region, rmin, rmax, guard ) ) return false;
        uint32_t uid = 0;
        for ( const auto & [u, m] : mf.heroMetadata ) if ( m.customExperience < 0 && !owned.count( u ) ) uid = u;
        if ( !uid ) { printf( "NO JAIL METADATA\n" ); _exit( 1 ); }
        auto & m = mf.heroMetadata[uid];
        const Captive & c = captives[who];
        m.race = c.race;
        m.customExperience = better ? 9000 : 6000; // level 8 or 6
        for ( size_t i = 0; i < c.army.size(); ++i ) {
            m.armyMonsterType[i] = c.army[i].first;
            m.armyMonsterCount[i] = better ? c.army[i].second * 3 / 2 : c.army[i].second;
        }
        for ( size_t i = 0; i < c.skills.size(); ++i ) {
            m.secondarySkill[i] = static_cast<int8_t>( c.skills[i].first );
            m.secondarySkillLevel[i] = static_cast<uint8_t>( c.skills[i].second );
        }
        return true;
    }

    // Three rewards in a row behind a monster, closed from behind by trees.
    bool tryTrio( int region, double rmin, double rmax, int guard, const std::vector<std::pair<OG, int>> & items )
    {
        const int s = startOf( region );
        for ( int attempt = 0; attempt < 6000; ++attempt ) {
            const int pt = pick( region, rmin, rmax );
            const int x = pt % W, y = pt / W;
            bool ok = true;
            for ( int a = -3; a <= 3 && ok; ++a )
                for ( int b = -4; b <= 2 && ok; ++b ) {
                    if ( !in( x + a, y + b ) ) { ok = false; break; }
                    const int t = id( x + a, y + b );
                    const bool core = std::abs( a ) < 3 && b > -4 && ( b < 1 || std::abs( a ) < 2 );
                    if ( region > 10 && !core ) continue;
                    if ( reg[t] != region || mz[t] ) ok = false;
                    if ( b > -4 && std::abs( a ) < 3 && ( occ[t] || keep[t] || road[t] || top[t] ) ) ok = false;
                    if ( wall[t] && b > -2 ) ok = false;
                }
            if ( !ok || ( y < 5 && region < 11 ) ) continue;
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
            for ( int k = 0; k < 3; ++k ) putItem( items[k].first, items[k].second, x - 1 + k, y - 1 );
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
            owned.insert( put( OG::KINGDOM_HEROES, color * 7 + 6, x, y + 1 ) );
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
    std::vector<int> walk( int start, const std::function<bool( int )> & stopAt, bool boats = false )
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
                const bool wt = world.getTile( t ).isWater(), wn = world.getTile( n ).isWater();
                if ( wt != wn ) {
                    if ( !boats ) continue;
                    if ( wn && world.getTile( n ).getMainObjectType() != MP2::OBJ_BOAT ) continue;
                    if ( wt && !world.getTile( n ).isSuitableForDisembarkation() ) continue;
                }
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

        if ( V == 1 )
            gates = { { 72, 26, false, 3, 1, 7 }, { 72, 118, false, 3, 8, 4 }, { 31, 50, true, 3, 0, 6 }, { 113, 50, true, 3, 7, 2 }, { 31, 94, true, 3, 3, 6 }, { 113, 94, true, 3, 8, 5 },
                      { 37, 20, true, 4, 0, 1 }, { 107, 20, true, 4, 1, 2 }, { 37, 124, true, 4, 3, 4 }, { 107, 124, true, 4, 4, 5 }, { 13, 72, false, 4, 0, 3 }, { 131, 72, false, 4, 2, 5 },
                      { 52, 42, true, 4, 6, 7 }, { 52, 102, true, 4, 6, 8 }, { 108, 72, false, 4, 7, 8 } };
        else
            gates = { { 47, 38, true, 3, 0, 6 }, { 97, 38, true, 3, 6, 2 }, { 47, 64, true, 3, 1, 7 }, { 97, 64, true, 3, 7, 4 }, { 47, 106, true, 3, 3, 8 }, { 97, 106, true, 3, 8, 5 },
                      { 22, 48, false, 4, 0, 1 }, { 22, 96, false, 4, 1, 3 }, { 122, 48, false, 4, 2, 4 }, { 122, 96, false, 4, 4, 5 },
                      { 60, 48, false, 4, 6, 7 }, { 84, 48, false, 4, 6, 7 }, { 60, 96, false, 4, 7, 8 }, { 84, 96, false, 4, 7, 8 } };
        for ( int t = 0; t < N; ++t ) reg[t] = regionAt( t % W, t / W );
        // Straight borders at the gates.
        for ( const auto & g : gates )
            for ( int a = -5; a <= 5; ++a )
                for ( int b = -5; b <= 5; ++b )
                    if ( in( g.x + a, g.y + b ) ) reg[id( g.x + a, g.y + b )] = ( g.vertical ? a : b ) < 0 ? g.a : g.b;
        // Whole lakes first, then the islands in them, in strips two rows high, which always have correct shores.
        for ( int pass = 0; pass < 2; ++pass )
            for ( int y = 0; y + 1 < W; ++y )
                for ( int x = 0; x < W; ++x ) {
                    const auto inside = [&]( int a ) { return a < W && reg[id( a, y )] >= 10 + pass && reg[id( a, y + 1 )] >= 10 + pass; };
                    if ( !inside( x ) ) continue;
                    int e = x;
                    while ( inside( e + 1 ) ) ++e;
                    if ( e > x ) Maps::setTerrainWithTransition( mf, id( x, y ), id( e, y + 1 ), pass ? Maps::Ground::GRASS : Maps::Ground::WATER );
                    x = e;
                }
        {
            int lost = 0, beach = 0;
            for ( int t = 0; t < N; ++t ) { lost += ( reg[t] == 10 ) != world.getTile( t ).isWater(); beach += world.getTile( t ).GetGround() == Maps::Ground::BEACH; }
            printf( "region shore changes %d, beach %d\n", lost, beach );
        }
        for ( int y = 0; y < W; ++y )
            for ( int x = 0; x < W; ++x ) {
                const int t = id( x, y );
                const bool water = world.getTile( t ).isWater();
                if ( water ) { reg[t] = 10; occ[t] = 1; }
                else if ( reg[t] == 10 ) {
                    // The transition made this tile land: it joins the nearest land.
                    for ( int r = 1; r < 4 && reg[t] == 10; ++r )
                        for ( int a = -r; a <= r; ++a )
                            for ( int b = -r; b <= r; ++b )
                                if ( in( x + a, y + b ) && reg[t] == 10 && reg[id( x + a, y + b )] != 10 ) reg[t] = reg[id( x + a, y + b )];
                }
                const int e = 1 + ( wob( x + y, 3 ) > 0.6 ? 1 : 0 );
                if ( x < e || y < e || x >= W - e || y >= W - e ) wall[t] = 1;
            }
        tilesOf.assign( 11 + islands.size(), {} );
        for ( int t = 0; t < N; ++t ) tilesOf[reg[t]].push_back( t );
        for ( int r = 0; r < static_cast<int>( tilesOf.size() ); ++r ) {
            if ( r == 9 || r == 10 ) continue;
            const int s = startOf( r );
            std::sort( tilesOf[r].begin(), tilesOf[r].end(), [s]( int a, int b ) { return std::hypot( a % W - s % W, a / W - s / W ) < std::hypot( b % W - s % W, b / W - s / W ); } );
            printf( "region %d: %zu tiles\n", r, tilesOf[r].size() );
        }
        for ( auto & p : pools ) p.clear();

        printf( "T0 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // A wall wherever two regions meet, so it never has holes.
        for ( int y = 0; y < W; ++y )
            for ( int x = 0; x < W; ++x )
                for ( int a = -2; a <= 2; ++a )
                    for ( int b = -2; b <= 2; ++b ) {
                        if ( ( std::abs( a ) == 2 || std::abs( b ) == 2 ) && a != 0 && b != 0 ) continue;
                        if ( in( x + a, y + b ) && reg[id( x, y )] < 10 && reg[id( x + a, y + b )] < 10 && reg[id( x + a, y + b )] != reg[id( x, y )] ) wall[id( x, y )] = 1;
                    }
        for ( const auto & g : gates ) carve( g );

        // Castles.
        for ( int h = 0; h < 6; ++h ) {
            castle( h, homes[h].cx, homes[h].cy, homes[h].color, true );
            setRoad( homes[h].cx, homes[h].cy + 1 );
            setRoad( homes[h].cx, homes[h].cy + 2 );
        }
        for ( int k = 0; k < 3; ++k ) {
            const int x = towns[k].cx, y = towns[k].cy;
            castle( 6 + k, x, y, -1, V == 1 || k == 1 );
            for ( auto & [uid, meta] : mf.castleMetadata ) {
                if ( !Maps::isDefaultCastleDefenderArmy( meta ) || ( V == 2 && k != 1 ) ) continue;
                if ( V == 2 ) {
                    meta.defenderMonsterType = { Monster::BLACK_DRAGON, Monster::TITAN, Monster::CRUSADER, Monster::POWER_LICH, Monster::GRAND_ELF };
                    meta.defenderMonsterCount = { 4, 4, 14, 16, 40 };
                    meta.customName = "Coroana";
                }
                else {
                    meta.defenderMonsterType = { Monster::GREEN_DRAGON, Monster::CYCLOPS, Monster::CRUSADER, Monster::POWER_LICH, Monster::GRAND_ELF };
                    meta.defenderMonsterCount = { 2, 5, 9, 10, 26 };
                    meta.customName = k == 0 ? "Straja Apusului" : k == 1 ? "Straja Rasaritului" : "Straja Sudului";
                }
            }
            setRoad( x, y + 1 );
            setRoad( x, y + 2 );
        }

        for ( const auto & g : gates ) {
            monster( g.x, g.y, g.level );
            for ( const int s : { -3, 3 } ) {
                const int t = g.vertical ? id( g.x + s, g.y ) : id( g.x, g.y + s );
                mustReach.push_back( t );
            }
        }

        printf( "T1 %.1f\n", clock() / 1e6 ); fflush( stdout );
        if ( V == 2 ) {
        // The vault: closed by a barrier, the tents which open it are in the west and in the east.
        const int vcx = 60, vcy = 84;
        for ( int a = -4; a <= 4; ++a )
            for ( int b = -4; b <= 3; ++b )
                if ( std::abs( a ) >= 3 || b <= -3 || b >= 2 ) wall[id( vcx + a, vcy + b )] = 1;
        for ( int a = -2; a <= 2; ++a )
            for ( int b = -2; b <= 1; ++b ) reg[id( vcx + a, vcy + b )] = 9;
        for ( int b = 2; b <= 4; ++b ) { wall[id( vcx, vcy + b )] = 0; keep[id( vcx, vcy + b )] = 1; }
        keep[id( vcx, vcy + 3 )] = 0;
        put( OG::ADVENTURE_MISCELLANEOUS, 51, vcx, vcy + 3 );
        mustReach.push_back( id( vcx, vcy + 4 ) );
        for ( const int a : { -2, 0, 2 } ) { const auto it = art( a ? MAJ : ISL ); putItem( it.first, it.second, vcx + a, vcy - 2 ); }
        put( OG::ADVENTURE_TREASURES, 9, vcx - 1, vcy - 2 );
        put( OG::ADVENTURE_TREASURES, 9, vcx + 1, vcy - 2 );
        put( OG::ADVENTURE_TREASURES, 9, vcx - 2, vcy - 1 );
        put( OG::ADVENTURE_TREASURES, 9, vcx + 2, vcy - 1 );
        put( OG::ADVENTURE_TREASURES, 7, vcx - 2, vcy );
        put( OG::ADVENTURE_TREASURES, 7, vcx + 2, vcy );
        monster( vcx, vcy, 5, 7, Monster::BLACK_DRAGON );
        }

        const auto M = []( int res ) { return fheroes2::getMineObjectInfoId( res, Maps::Ground::GRASS ); };
        const OG mine = OG::ADVENTURE_MINES, dw = OG::ADVENTURE_DWELLINGS, pw = OG::ADVENTURE_POWER_UPS, ms = OG::ADVENTURE_MISCELLANEOUS, tr = OG::ADVENTURE_TREASURES,
                 ar = OG::ADVENTURE_ARTIFACTS;

        std::vector<int> who = { 0, 1, 2, 3, 4, 5 };
        std::shuffle( who.begin(), who.end(), rng );
        for ( int h = 0; h < 6; ++h ) {
            need( tryObject( mine, M( Resource::WOOD ), h, 6, 9, 0 ) );
            need( tryObject( mine, M( Resource::ORE ), h, 6, 9, 0 ) );
            need( tryObject( mine, M( Resource::GOLD ), h, 12, 19, 3 ) );
            need( tryObject( ms, 35 + ( h == 0 || h == 5 ? 0 : h == 1 || h == 4 ? 1 : 2 ), h, 13, 20, 4 ) ); // portals between opposite homes
            for ( const int r : { Resource::MERCURY, Resource::SULFUR, Resource::CRYSTAL, Resource::GEMS } ) need( tryObject( mine, M( r ), h, 8, 18, 2 ) );
            need( tryObject( ms, 4, h, 7, 18, 0 ) ); // windmill
            need( tryObject( ms, 24, h, 7, 18, 0 ) ); // water wheel
            need( tryTrio( h, 10, 19, 4, { art( MIN ), { tr, 9 }, art( MAJ ) } ) );
            need( tryTrio( h, 9, 19, 3, { scroll(), { tr, 9 }, art( MIN ) } ) );
            need( tryTrio( h, 9, 19, 2, { { tr, 9 }, art( TRE ), { tr, 9 } } ) );
            need( tryTrio( h, 7, 19, 2, { { tr, 9 }, art( TRE ), { tr, 10 } } ) );
            need( tryObject( mine, M( Resource::GOLD ), h, 13, 19, 4 ) ); // a second, better guarded set
            need( tryObject( mine, M( Resource::WOOD ), h, 11, 19, 2 ) );
            need( tryObject( mine, M( Resource::ORE ), h, 11, 19, 2 ) );
            need( tryTrio( h, 10, 19, 3, { { tr, 7 }, art( MIN ), { tr, 9 } } ) );
            need( tryTrio( h, 9, 19, 2, { art( TRE ), { tr, 9 }, art( TRE ) } ) );
            need( tryJail( h, 7, 19, 3, who[h], false ) );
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
        std::shuffle( who.begin(), who.end(), rng );
        const std::vector<int> lands = V == 1 ? std::vector<int>{ 6, 7, 8 } : std::vector<int>{ 6, 8 };
        for ( const int w : lands ) {
            need( tryObject( mine, M( Resource::GOLD ), w, 5, 14, 4 ) );
            need( tryObject( dw, w == 6 ? 22 : w == 7 ? 23 : 24, w, 5, 14, 3 ) ); // second altar
            need( tryObject( dw, 8, w, 5, 14, 2 ) ); // tree city
            need( tryObject( pw, 22, w, 4, 14, 3 ) ); // arena
            if ( V == 2 ) need( tryObject( ms, 59, w, 6, 14, 4 ) ); // tent with the password
            for ( const int r : { Resource::WOOD, Resource::ORE, Resource::MERCURY, Resource::SULFUR, Resource::CRYSTAL, Resource::GEMS } )
                need( tryObject( mine, M( r ), w, 4, 14, r == Resource::WOOD || r == Resource::ORE ? 1 : 3 ) );
            need( tryTrio( w, 5, 14, 4, { { tr, 9 }, art( MAJ ), art( MIN ) } ) );
            need( tryTrio( w, 5, 14, 3, { { tr, 7 }, art( MIN ), { tr, 9 } } ) );
            need( tryObject( mine, M( Resource::GOLD ), w, 7, 14, 4 ) );
            need( tryJail( w, 5, 14, 4, who[w - 6], true ) );
            need( tryTrio( w, 5, 14, 3, { { tr, 9 }, art( TRE ), scroll() } ) );
            need( tryObject( dw, w == 6 ? 21 : w == 7 ? 24 : 23, w, 4, 14, 2 ) ); // summoning altar
            need( tryObject( pw, 20, w, 4, 14, 3 ) ); // tree of knowledge
            need( tryObject( pw, 16, w, 4, 14, 2 ) );
            need( tryObject( ms, 32, w, 4, 14, 0 ) ); // trading post
            need( tryObject( ms, 47, w, 4, 14, 0 ) ); // stables
            need( tryObject( ms, 9, w, 4, 14, 0 ) );
            need( tryObject( pw, 7, w, 4, 14, 0 ) );
            if ( V == 2 ) need( tryObject( ms, 4, w, 4, 14, 0 ) );
        }
        if ( V == 1 ) {
            need( tryObject( pw, 21, 6, 5, 14, 3 ) ); // xanadu
            need( tryObject( ms, 2, 6, 4, 14, 0 ) ); // hill fort
            need( tryObject( ms, 46, 7, 4, 14, 0 ) ); // alchemist's tower
            need( tryObject( pw, 19, 7, 4, 14, 0 ) ); // temple
            need( tryObject( ms, 40, 8, 4, 14, 0 ) ); // foundry
            need( tryObject( ms, 31, 8, 4, 14, 0 ) ); // sphinx
        }
        else {
            need( tryObject( dw, 16, 7, 6, 14, 5 ) ); // dragon city
            need( tryObject( mine, M( Resource::GOLD ), 7, 7, 14, 4 ) );
            need( tryObject( mine, M( Resource::GOLD ), 7, 7, 14, 4 ) );
            need( tryObject( pw, 21, 7, 5, 14, 3 ) ); // xanadu
            for ( const int r : { Resource::MERCURY, Resource::SULFUR, Resource::CRYSTAL, Resource::GEMS } ) need( tryObject( mine, M( r ), 7, 5, 14, 3 ) );
            need( tryTrio( 7, 6, 14, 5, { art( MAJ ), { tr, 7 }, art( MAJ ) } ) );
            need( tryTrio( 7, 6, 14, 4, { art( MIN ), { tr, 9 }, art( MIN ) } ) );
            need( tryJail( 7, 5, 14, 4, who[1], true ) );
            for ( const int r : { Resource::WOOD, Resource::ORE } ) need( tryObject( mine, M( r ), 7, 5, 14, 2 ) );
            need( tryTrio( 7, 6, 14, 4, { { tr, 9 }, art( MAJ ), { tr, 9 } } ) );
            need( tryTrio( 7, 6, 14, 3, { scroll(), { tr, 9 }, { tr, 7 } } ) );
            need( tryObject( pw, 16, 7, 4, 14, 2 ) );
            need( tryObject( ms, 46, 7, 4, 14, 0 ) ); // alchemist's tower
            need( tryObject( ms, 2, 7, 4, 14, 0 ) ); // hill fort
            need( tryObject( ms, 40, 7, 4, 14, 0 ) ); // foundry
            need( tryObject( pw, 19, 7, 4, 14, 0 ) ); // temple
            need( tryObject( ms, 9, 7, 4, 14, 0 ) );
            need( tryObject( ms, 9, 7, 4, 14, 0 ) );
            need( tryObject( ms, 31, 7, 4, 14, 0 ) ); // sphinx
        }
        // The islands: the three parts of Anduran's armour and other rare things.
        {
            std::vector<int> set = { Artifact::SWORD_ANDURAN, Artifact::BREASTPLATE_ANDURAN, Artifact::HELMET_ANDURAN };
            std::shuffle( set.begin(), set.end(), rng );
            std::vector<int> isl;
            for ( size_t k = V == 1 ? 1 : 0; k < islands.size(); ++k ) isl.push_back( 11 + static_cast<int>( k ) );
            std::shuffle( isl.begin(), isl.end(), rng );
            if ( V == 1 ) {
                need( tryObject( dw, 16, 11, 0, 14, 5 ) ); // dragon city
                need( tryTrio( 11, 0, 14, 5, { art( ISL ), { tr, 9 }, art( ISL ) } ) );
            }
            for ( size_t k = 0; k < isl.size(); ++k ) {
                if ( k < 3 ) need( tryTrio( isl[k], 0, 14, 4, { { tr, 9 }, fixedArt( set[k] ), { tr, 7 } } ) );
                else need( tryTrio( isl[k], 0, 14, 4, { { tr, 9 }, art( ISL ), art( MAJ ) } ) );
            }
        }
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
        const auto landAt = [&]( int t, int r ) { return reg[t] == r; };
        (void)landAt;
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
            std::set<int> touched;
            for ( const auto & o : Maps::getGroundLevelOccupiedTileOffset( Maps::getObjectInfo( g, i ) ) ) touched.insert( reg[id( x + o.x, y + o.y )] );
            bool ok = true;
            for ( const int r : touched )
                if ( r != 9 && r != 10 && ok ) ok = allReachable( r, startOf( r ) );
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

        // Ultimate artifact: on the dragon island or near the middle castle.
        for ( int a = 0; a < 5000; ++a ) {
            const int t = pick( V == 1 ? 11 : 7, 0, 10 );
            const int x = t % W, y = t / W;
            if ( occ[t] || keep[t] || wall[t] || mz[t] || top[t] || road[t] ) continue;
            const uint32_t uid = put( ar, 95, x, y );
            mf.artifactMetadata[uid].radius = V == 1 ? 3 : 9;
            break;
        }

        // Boats wait on the water next to a free shore, which stays free.
        std::vector<char> wocc( N, 0 );
        const auto putW = [&]( int i, int x, int y, int clear ) {
            for ( int a = -clear; a <= clear; ++a )
                for ( int b = -clear; b <= clear; ++b )
                    if ( !in( x + a, y + b ) || reg[id( x + a, y + b )] != 10 || wocc[id( x + a, y + b )] || top[id( x + a, y + b )] ) return false;
            if ( !Maps::Random_Generator::putObjectOnMap( mf, world.getTile( x, y ), OG::ADVENTURE_WATER, i ) ) return false;
            wocc[id( x, y )] = 1;
            return true;
        };
        const auto boats = [&]( int region, int ymin, int ymax, int count ) {
            const auto d = flood( startOf( region ), false );
            for ( int k = 0; k < count; ++k ) {
                bool done = false;
                for ( int a = 0; a < 20000 && !done; ++a ) {
                    const int t = tilesOf[10][rnd( 0, static_cast<int>( tilesOf[10].size() ) - 1 )];
                    const int x = t % W, y = t / W;
                    if ( y < ymin || y > ymax ) continue;
                    int shore = -1;
                    for ( const auto & [p, q] : std::vector<std::pair<int, int>>{ { 0, 1 }, { 0, -1 }, { 1, 0 }, { -1, 0 } } ) {
                        const int n = id( x + p, y + q );
                        if ( in( x + p, y + q ) && reg[n] == region && d[n] >= 0 && !mz[n] && !occ[n] && !act[n] && !wall[n] ) shore = n;
                    }
                    if ( shore < 0 ) continue;
                    bool near = false;
                    for ( int p = -5; p <= 5; ++p )
                        for ( int q = -5; q <= 5; ++q )
                            if ( in( x + p, y + q ) && wocc[id( x + p, y + q )] ) near = true;
                    if ( near || !putW( 4, x, y, 0 ) ) continue;
                    mustReach.push_back( shore );
                    for ( int p = -1; p <= 1; ++p )
                        for ( int q = -1; q <= 1; ++q )
                            if ( reg[id( shore % W + p, shore / W + q )] == region ) keepT( shore % W + p, shore / W + q );
                    done = true;
                }
                need( done );
            }
        };
        if ( V == 1 ) for ( const int r : { 6, 7, 8 } ) boats( r, 0, W, 3 );
        else { boats( 6, 0, 71, 4 ); boats( 8, 72, W, 4 ); }
        for ( int half = 0; half < ( V == 1 ? 1 : 2 ); ++half ) {
            const int lo = V == 1 ? 0 : half ? 72 : 0, hi = V == 1 ? W : half ? W : 71;
            const auto water = [&]( int i, int clear, int count ) {
                for ( int k = 0; k < count; ++k )
                    for ( int a = 0; a < 4000; ++a ) {
                        const int t = tilesOf[10][rnd( 0, static_cast<int>( tilesOf[10].size() ) - 1 )];
                        if ( t / W < lo || t / W > hi ) continue;
                        if ( putW( i, t % W, t / W, clear ) ) break;
                    }
            };
            water( 8, 2, 2 ); // shipwrecks
            water( 10, 2, 1 ); // mermaid
            water( 5, 1, V == 1 ? 3 : 2 ); // survivors, each gives an artifact
            water( 1, 1, V == 1 ? 7 : 4 ); // sea chests
            water( 2, 1, V == 1 ? 7 : 4 ); // flotsam
            water( 3, 1, 1 ); // buoy
        }
        // Small things on the islands.
        for ( size_t k = 0; k < islands.size(); ++k ) {
            const int r = 11 + static_cast<int>( k );
            for ( int n = 0; n < ( V == 1 && k == 0 ? 4 : 2 ); ++n ) tryObject( tr, 9, r, 0, 14, 0 );
            for ( const int o : { 10, 6 } ) tryObject( tr, o, r, 0, 14, 0 );
        }

        printf( "T6 %.1f\n", clock() / 1e6 ); fflush( stdout );
        // Free pickups.
        for ( int h = 0; h < 9; ++h ) {
            const bool home = h < 6;
            for ( const int r : { 0, 2, 0, 2, 0, 2, 1, 3, 4, 5, 6, 1, 3, 4, 5, 6 } ) need( tryObject( tr, r, h, 4, home ? 15 : 13, 0 ) );
            for ( int k = 0; k < ( home ? 18 : 14 ); ++k ) need( tryObject( tr, 8, h, 5, home ? 19 : 14, 0 ) );
            for ( int k = 0; k < ( home ? 16 : 13 ); ++k ) need( tryObject( tr, 9, h, 7, home ? 19 : 14, 0 ) );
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
                if ( in( x, y ) && reg[id( x, y )] == 9 ) continue;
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

        mf.name = V == 1 ? "Insula Dragonilor" : "Doua Lacuri";
        mf.description = V == 1 ? "Sase regate in jurul unui lac mare. In mijlocul lui, pe Insula Dragonilor, dorm comori pazite, iar insulele mici ascund cele trei piese ale armurii lui Anduran. "
                                  "Barcile asteapta la mal, in tinuturile din jurul lacului. In inchisori sunt eroi buni de eliberat. Calculatoarele primesc ajutor in fiecare saptamana."
                                : "Trei regate in vest, trei in est, iar intre ele doua lacuri cu insule si castelul Coroana. Pe insule sunt piesele armurii lui Anduran si alte artefacte rare. "
                                  "Barcile asteapta la mal. In inchisori sunt eroi buni de eliberat. Calculatoarele primesc ajutor in fiecare saptamana.";
        mf.difficulty = 2;
        mf.mainLanguage = fheroes2::SupportedLanguage::English;
        mf.rumors = { "Sabia, platosa si coiful lui Anduran sunt pe trei insule diferite. Cine le aduna pe toate imbraca armura intreaga.", "In inchisori stau eroi cu experienta. Paznicii lor nu se dau usor la o parte.",
                      "Portalurile duc in regatul din partea opusa. Si drumul merge in ambele sensuri." };
        if ( V == 1 ) mf.rumors.push_back( "Cea mai mare comoara a tinutului e ingropata pe Insula Dragonilor, in mijlocul lacului." );
        else { mf.rumors.push_back( "Cortul care stie parola comorii e pazit, unul in nord si unul in sud." ); mf.rumors.push_back( "In comoara din centru dorm sapte dragoni negri." ); }
        Maps::Map_Format::DailyEvent ev;
        ev.computerPlayerColors = 63;
        ev.humanPlayerColors = 0;
        ev.firstOccurrenceDay = 8;
        ev.repeatPeriodInDays = 7;
        ev.resources = Funds( 5, 2, 5, 2, 2, 2, 3000 );
        mf.dailyEvents.push_back( ev );
        Maps::Map_Format::DailyEvent hi;
        hi.message = ( V == 1 ? std::string( "Bine ati venit in jurul Lacului Dragonilor!" ) : std::string( "Bine ati venit in tinutul celor Doua Lacuri!" ) ) + " Patru regate sunt conduse de calculator si se intaresc in fiecare saptamana. Cuceriti minele repede si nu lasati granitele fara aparare.";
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
            if ( tile.GetGround() != Maps::Ground::GRASS && !tile.isWater() ) ++notGrass;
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
                for ( int r = 0; r < 9; ++r )
                    if ( t == startOf( r ) && !( r < 6 && &homes[r] == &h ) ) ++leak;
            }
            int freeArt = 0;
            for ( int t = 0; t < N; ++t )
                if ( d[t] >= 0 && world.getTile( t ).getMainObjectType() == MP2::OBJ_ARTIFACT ) { ++freeArt; printf( "  free artifact at %d,%d from %d,%d\n", t % W, t / W, par[t] % W, par[t] / W ); if ( freeArt < 4 ) for ( int u = t, k = 0; u >= 0 && k < 5; u = par[u], ++k ) printf( "   %d,%d pass %x %s\n", u % W, u / W, world.getTile( u ).GetPassable(), MP2::StringObject( world.getTile( u ).getMainObjectType() ) ); }
            const auto full = walk( id( h.cx, h.cy + 2 ), [&]( int t ) { return isAct( t ) && world.getTile( t ).getMainObjectType() != MP2::OBJ_MONSTER && world.getTile( t ).getMainObjectType() != MP2::OBJ_BARRIER && !MP2::isPickupObject( world.getTile( t ).getMainObjectType() ) && world.getTile( t ).getMainObjectType() != MP2::OBJ_BOAT; }, true );
            int unreachable = 0;
            for ( int t = 0; t < N; ++t )
                if ( isAct( t ) && full[t] < 0 && world.getTile( t ).getMainObjectType() != MP2::OBJ_COAST ) {
                    ++unreachable;
                    printf( "  unreachable %s at %d,%d\n", MP2::StringObject( world.getTile( t ).getMainObjectType() ), t % W, t / W );
                }
            printf( "home %d,%d: free tiles %d, free objects %d, leak %d, unreachable %d\n", h.cx, h.cy, free, act2, leak, unreachable );
            bad += leak + unreachable + freeArt;
        }
        // By land only: every castle and town must still be reachable. With a boat: no reward on the islands without a fight.
        const auto land = walk( startOf( 0 ), [&]( int t ) { const auto o = world.getTile( t ).getMainObjectType(); return isAct( t ) && o != MP2::OBJ_MONSTER && !MP2::isPickupObject( o ); } );
        int cutOff = 0, landings = 0;
        std::map<std::string, int> arts;
        for ( int t = 0; t < N; ++t ) {
            const auto type = world.getTile( t ).getMainObjectType();
            if ( type == MP2::OBJ_ARTIFACT ) ++arts[getArtifactFromTile( world.getTile( t ) ).GetName()];
            if ( type == MP2::OBJ_JAIL )
                if ( Heroes * h = const_cast<Heroes *>( world.GetHeroes( Maps::GetPoint( t ) ) ) )
                    printf( "jail %d,%d %s %s level %d att %d def %d pow %d kno %d army %.0f %s | %s\n", t % W, t / W, h->GetName().c_str(), Race::String( h->GetRace() ), h->GetLevel(), h->GetAttack(), h->GetDefense(),
                            h->GetPower(), h->GetKnowledge(), h->GetArmy().GetStrength(), h->GetArmy().String().c_str(), h->GetSecondarySkills().String().c_str() );
        }
        printf( "%zu kinds of artifacts:", arts.size() );
        for ( const auto & [k, v] : arts ) printf( " %s x%d,", k.c_str(), v );
        printf( "\n" );
        for ( int r = 0; r < 9; ++r ) cutOff += land[startOf( r )] < 0;
        int easy = 0;
        for ( int r = 6; r < 9; ++r ) {
            const auto d = walk( startOf( r ), [&]( int t ) { return ( isAct( t ) && world.getTile( t ).getMainObjectType() != MP2::OBJ_BOAT ) || isGuarded( t ); }, true );
            for ( int t = 0; t < N; ++t )
                if ( d[t] >= 0 && world.getTile( t ).getMainObjectType() == MP2::OBJ_ARTIFACT ) { ++easy; printf( "  easy artifact %d,%d\n", t % W, t / W ); }
            for ( size_t k = 0; k < islands.size(); ++k ) landings += d[startOf( 11 + static_cast<int>( k ) )] >= 0;
        }
        printf( "castles cut off by water %d, easy artifacts %d, island landings %d of %zu\n", cutOff, easy, landings, 3 * islands.size() );
        bad += cutOff + easy;
        printf( "TOTAL bad %d\n", bad );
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
