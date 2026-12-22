// Same test protocol as Driver.lean, calling the unmodified pinned crate.
use serde_json::{json, Value};
use std::io::{self, BufRead, Read};
use truco_engine::{Engine, EngineError, Match, MatchState, Score};

// Treat input conversion errors as failed commands, before mutating the match.
macro_rules! decode {
    ($value:expr) => {
        serde_json::from_value($value.clone()).map_err(|_| EngineError::InvalidInitialState)?
    };
}

fn run(g: &mut Match, j: &Value) -> Result<(), EngineError> {
    match j["op"].as_str().unwrap_or_default() {
        "init" => *g = Match::new(decode!(j["dealer"]), decode!(j["score"]))?,
        "load" => {
            let h = Engine::from_state(decode!(j["state"]))?;
            *g = Match::from_state(MatchState {
                next_dealer: h.state().dealer,
                score: h.state().score.clone(),
                winner: None,
                current_hand: Some(h.export_state()),
            })?;
        }
        "restore" => *g = Match::from_state(decode!(j["game"]))?,
        "roundtrip" => *g = Match::from_state(g.export_state())?,
        "start" => {
            g.start_hand(decode!(j["turnup"]), decode!(j["hands"]))?;
        }
        "current" => {
            g.apply_action_for_current_player(&decode!(j["action"]))?;
        }
        "view" => {
            g.player_view(decode!(j["player"]))?;
        }
        "act" => g.apply_action(decode!(j["player"]), &decode!(j["action"]))?,
        _ => return Err(EngineError::InvalidInitialState),
    }
    Ok(())
}

fn main() {
    let mut g = Match::new(0, Score { zero: 0, one: 0 }).unwrap();
    let mut input = io::stdin().lock();
    let framed = std::env::args().nth(1).as_deref() == Some("--frames");
    let mut payload = Vec::new();
    loop {
        payload.clear();
        if framed {
            let mut len = [0u8; 4];
            if input.read(&mut len[..1]).unwrap() == 0 {
                break;
            }
            input.read_exact(&mut len[1..]).unwrap();
            payload.resize(u32::from_be_bytes(len) as usize, 0);
            input.read_exact(&mut payload).unwrap();
        } else if input.read_until(b'\n', &mut payload).unwrap() == 0 {
            break;
        }
        let j: Value = serde_json::from_slice(&payload).unwrap_or(Value::Null);
        let err = run(&mut g, &j).err().map(|e| e.code());
        let query = |p, strategic| {
            let r = if strategic {
                g.strategic_legal_actions(p)
            } else {
                g.legal_actions(p)
            };
            match r {
                Ok(xs) => json!(xs),
                Err(e) => json!(e.code()),
            }
        };
        let current = [
            g.legal_actions_for_current_player(),
            g.strategic_legal_actions_for_current_player(),
        ]
        .map(|r| match r {
            Ok(xs) => json!(xs),
            Err(e) => json!(e.code()),
        });
        println!(
            "{}",
            json!({"error":err,"result":{
            "current":current,"view":g.public_view(), "players":[g.player_view(0).unwrap(),g.player_view(1).unwrap()],
            "saved":g.export_state(),"legal":[query(0,false),query(1,false)],
            "strategic":[query(0,true),query(1,true)]}})
        );
    }
}
