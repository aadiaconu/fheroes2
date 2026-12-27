/***************************************************************************
 *   fheroes2: https://github.com/ihhub/fheroes2                           *
 *   Copyright (C) 2026                                             *
 *                                                                         *
 *   This program is free software; you can redistribute it and/or modify  *
 *   it under the terms of the GNU General Public License as published by  *
 *   the Free Software Foundation; either version 2 of the License, or     *
 *   (at your option) any later version.                                   *
 *                                                                         *
 *   This program is distributed in the hope that it will be useful,       *
 *   but WITHOUT ANY WARRANTY; without even the implied warranty of        *
 *   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the         *
 *   GNU General Public License for more details.                          *
 *                                                                         *
 *   You should have received a copy of the GNU General Public License     *
 *   along with this program; if not, write to the                         *
 *   Free Software Foundation, Inc.,                                       *
 *   59 Temple Place - Suite 330, Boston, MA  02111-1307, USA.             *
 ***************************************************************************/

#pragma once

#include <cstdint>
#include <string>

#include "game_mode.h"

class Kingdom;

// Standalone maps can be chained as levels by their file names: "Name_nivel1.fh2m" is followed by "Name_nivel2.fh2m" and so on. The map
// extension does not matter. After a victory the most experienced hero of the player moves to the next level.
namespace Game
{
    // The part of every troop of the hero that goes to the next level.
    constexpr uint32_t nextLevelTroopPercentage{ 50 };

    // Returns the name (in lower case and without an extension) of the level that follows the given map or an empty string if this map is not a level.
    std::string getNextLevelName( const std::string & mapFilePath );

    // If the current map is followed by another level, remembers the best hero of the kingdom and returns true.
    bool prepareNextLevel( const Kingdom & kingdom );

    // Loads the level found by prepareNextLevel() and gives the remembered hero to the player.
    fheroes2::GameMode startNextLevel();

    // Returns true only once after a level was started by startNextLevel().
    bool isFirstTurnOfNextLevel();
}
