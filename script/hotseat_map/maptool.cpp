#include <cstdio>
#include <cstdlib>
#include <string>
#include "map_object_info.h"
#include "mp2.h"
int mapToolList()
{
    for ( int g = 3; g < 20; ++g ) {
        const auto & v = Maps::getObjectsByGroup( static_cast<Maps::ObjectGroup>( g ) );
        for ( size_t i = 0; i < v.size(); ++i ) {
            int x0 = 0, x1 = 0, y0 = 0, y1 = 0;
            for ( const auto & p : Maps::getGroundLevelOccupiedTileOffset( v[i] ) ) { x0 = std::min( x0, p.x ); x1 = std::max( x1, p.x ); y0 = std::min( y0, p.y ); y1 = std::max( y1, p.y ); }
            printf( "%d %zu %s icn%d/%u x%d..%d y%d..%d m%u,%u\n", g, i, MP2::StringObject( v[i].objectType ), (int)v[i].groundLevelParts[0].icnType, v[i].groundLevelParts[0].icnIndex, x0, x1, y0, y1, v[i].metadata[0], v[i].metadata[1] );
        }
    }
    return 0;
}
