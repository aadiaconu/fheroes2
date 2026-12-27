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

#include "game_levels.h"

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <optional>
#include <utility>

#include "army_troop.h"
#include "artifact.h"
#include "castle.h"
#include "color.h"
#include "dialog.h"
#include "dir.h"
#include "game.h"
#include "game_mainmenu_ui.h"
#include "game_over.h"
#include "heroes.h"
#include "kingdom.h"
#include "logging.h"
#include "maps_fileinfo.h"
#include "math_base.h"
#include "players.h"
#include "race.h"
#include "settings.h"
#include "system.h"
#include "tools.h"
#include "translations.h"
#include "ui_dialog.h"
#include "ui_language.h"
#include "world.h"

namespace
{
    std::string nextLevelPath;
    std::optional<Heroes::CarryOver> carriedHero;
    bool isNextLevelJustStarted{ false };

    std::string getLowerCaseStem( const std::string & filePath )
    {
        const std::string fileName = StringLower( System::GetFileName( filePath ) );
        return fileName.substr( 0, fileName.rfind( '.' ) );
    }

    bool isResurrectionMap( const std::string & filePath )
    {
        return StringLower( filePath ).rfind( ".fh2m" ) != std::string::npos;
    }

    std::string findMap( const std::string & lowerCaseStem )
    {
        for ( const char * extension : { ".fh2m", ".mx2", ".mp2" } ) {
            for ( const std::string & path : Settings::FindFiles( "maps", extension, false ) ) {
                if ( getLowerCaseStem( path ) == lowerCaseStem ) {
                    return path;
                }
            }
        }

        return {};
    }

    // A map must not be won right after its start because of an artifact brought by the hero.
    void removeVictoryArtifacts( BagArtifacts & artifacts, const Maps::FileInfo & mapInfo )
    {
        if ( ( mapInfo.ConditionWins() & GameOver::WINS_ARTIFACT ) == 0 ) {
            return;
        }

        for ( Artifact & artifact : artifacts ) {
            if ( mapInfo.WinsFindUltimateArtifact() ? artifact.isUltimate() : ( artifact.GetID() == mapInfo.WinsFindArtifactID() ) ) {
                artifact.Reset();
            }
        }
    }

    void giveCarriedHero( Kingdom & kingdom, const Heroes::CarryOver & carryOver )
    {
        if ( kingdom.GetHeroes().empty() ) {
            const VecCastles & castles = kingdom.GetCastles();
            Heroes * hero = world.GetHeroForHire( carryOver.race );

            if ( castles.empty() || hero == nullptr || !hero->Recruit( *castles.front() ) ) {
                ERROR_LOG( "There is no place on the map for the hero from the previous level." )
                return;
            }
        }

        Heroes * hero = kingdom.GetHeroes().front();
        assert( hero != nullptr );

        // Use the very same hero if possible. Otherwise their double could be hired in a castle.
        Heroes * sameHero = world.GetHeroes( carryOver.id );
        if ( sameHero != nullptr && sameHero != hero && sameHero->isAvailableForHire() && hero != world.GetHeroesCondLoss() ) {
            const fheroes2::Point position = hero->GetCenter();
            const Castle * castle = hero->inCastle();

            hero->Dismiss( 0 );

            const bool isRecruited = ( castle != nullptr ) ? sameHero->Recruit( *castle ) : sameHero->Recruit( kingdom.GetColor(), position );
            if ( !isRecruited ) {
                assert( 0 );
                return;
            }

            hero = sameHero;
        }
        else if ( sameHero != nullptr && sameHero != hero ) {
            // This hero already belongs to somebody else on this map. Let that one look like the hero who is being replaced.
            hero->swapAppearance( *sameHero );
        }

        hero->applyCarryOver( carryOver );

        // The scouting skill of the hero might be better than the default one.
        hero->Scout( hero->GetIndex() );
    }
}

std::string Game::getNextLevelName( const std::string & mapFilePath )
{
    const std::string name = getLowerCaseStem( mapFilePath );
    const std::string marker( "_nivel" );

    const size_t markerPos = name.rfind( marker );
    if ( markerPos == std::string::npos ) {
        return {};
    }

    const std::string number = name.substr( markerPos + marker.size() );
    if ( number.empty() || number.size() > 3 || !std::all_of( number.begin(), number.end(), []( const char c ) { return c >= '0' && c <= '9'; } ) ) {
        return {};
    }

    return name.substr( 0, markerPos + marker.size() ) + std::to_string( std::stoi( number ) + 1 );
}

bool Game::prepareNextLevel( const Kingdom & kingdom )
{
    nextLevelPath.clear();
    carriedHero.reset();

    const std::string nextLevelName = getNextLevelName( Settings::Get().getCurrentMapInfo().filename );
    if ( nextLevelName.empty() ) {
        return false;
    }

    nextLevelPath = findMap( nextLevelName );
    if ( nextLevelPath.empty() ) {
        // This was the last level.
        return false;
    }

    const VecHeroes & heroes = kingdom.GetHeroes();
    const auto bestHero
        = std::max_element( heroes.begin(), heroes.end(), []( const Heroes * left, const Heroes * right ) { return left->GetExperience() < right->GetExperience(); } );

    if ( bestHero == heroes.end() ) {
        fheroes2::showStandardTextMessage( _( "Next level" ), _( "You have no hero left, so you start the next level with a new one." ), Dialog::OK );
        return true;
    }

    carriedHero = ( *bestHero )->getCarryOver( nextLevelTroopPercentage );

    std::string message( _( "%{name} goes to the next level with all skills, spells and artifacts, and with half of the army." ) );
    StringReplace( message, "%{name}", ( *bestHero )->GetName() );
    fheroes2::showStandardTextMessage( _( "Next level" ), std::move( message ), Dialog::OK );

    return true;
}

fheroes2::GameMode Game::startNextLevel()
{
    const std::string mapPath = std::exchange( nextLevelPath, {} );
    std::optional<Heroes::CarryOver> carryOver = std::exchange( carriedHero, std::nullopt );

    const auto showError = []() {
        fheroes2::drawMainMenuScreen();
        fheroes2::showStandardTextMessage( _( "Warning" ), _( "The map is corrupted or doesn't exist." ), Dialog::OK );
        return fheroes2::GameMode::MAIN_MENU;
    };

    Settings & conf = Settings::Get();

    // This also removes the mark of a loaded game.
    conf.SetGameType( Game::TYPE_STANDARD );

    Maps::FileInfo mapInfo;
    const bool isMapInfoRead = isResurrectionMap( mapPath ) ? mapInfo.readResurrectionMap( mapPath, false, fheroes2::getCurrentLanguage() )
                                                            : mapInfo.readMP2Map( mapPath, false );
    if ( !isMapInfoRead ) {
        return showError();
    }

    conf.setCurrentMapInfo( mapInfo );

    Players & players = conf.GetPlayers();

    // If the map allows any race, the towns of the player should match the hero.
    if ( carryOver ) {
        for ( Player * player : players ) {
            if ( player->GetControl() == CONTROL_HUMAN && player->GetRace() == Race::RAND && ( carryOver->race & Race::ALL ) ) {
                player->SetRace( carryOver->race );
            }
        }
    }

    players.SetStartGame();

    const bool isLoaded = ( mapInfo.version == GameVersion::RESURRECTION ) ? world.loadResurrectionMap( mapInfo.filename )
                                                                           : world.LoadMapMP2( mapInfo.filename, mapInfo.version == GameVersion::SUCCESSION_WARS );
    if ( !isLoaded ) {
        return showError();
    }

    if ( carryOver ) {
        removeVictoryArtifacts( carryOver->artifacts, mapInfo );
        giveCarriedHero( world.GetKingdom( static_cast<PlayerColor>( Players::HumanColors() ) ), *carryOver );
    }

    isNextLevelJustStarted = true;

    return fheroes2::GameMode::START_GAME;
}

bool Game::isFirstTurnOfNextLevel()
{
    return std::exchange( isNextLevelJustStarted, false );
}
