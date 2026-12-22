import Truco.Undo
import Truco.BidReplay
import Truco.TerminalReplay
import Truco.Replay
import Truco.Progress

namespace Truco.Engine

/-- One genuine fresh deal, followed only by successful actions. -/
def Dealt (h : Hand) : Prop :=
  ∃ d s t cs, champion s = none ∧ Valid (deal d s t cs) ∧ BidReach (deal d s t cs) h

private theorem Dealt.extend {g h : Hand} (start : Dealt g) (path : BidReach g h) : Dealt h := by
  obtain ⟨d,s,t,cs,live,v,run⟩ := start
  exact ⟨d,s,t,cs,live,v,run.trans path⟩

private theorem play_reachable {h : Hand}
    (v : Valid h) (full : h.completeRounds) (ph : h.phase = .play) : Dealt h := by
  by_cases empty : h.rounds = []
  · exact replay_opening v empty (.inl ph)
  cases e : h.lead with
  | some a =>
    obtain ⟨g,good,gp,all,rs,absent,step⟩ := undo_lead v ph full empty a e
    exact (play_reachable good all gp).extend (.single step)
  | none =>
    obtain ⟨live,terms,verdict⟩ := status_live v.status
      (show h.actor = some h.cardTurn by simp [Hand.actor,ph])
    obtain ⟨g,good,gp,all,len,p,a,step⟩ := undo_reply v.board v.count v.unique full ph
      live terms e empty (before_last_open h verdict)
    rw [Hand.settle,verdict] at step
    exact (play_reachable good all gp).extend (.single step)
termination_by 2 * h.rounds.length + h.lead.toList.length
decreasing_by
  · have : g.lead.toList.length ≤ 1 := by cases g.lead <;> simp
    omega
  · simp [rs,e,absent]

private theorem live_reachable {h : Hand}
    (v : Valid h) (full : h.completeRounds) (live : h.winner = none) : Dealt h := by
  cases ph : h.phase with
  | done => simp [Hand.winner,ph] at live
  | play => exact play_reachable v full ph
  | pending o =>
    obtain ⟨g,good,gp,rs,_,_,_,_,_,_,path⟩ := pending_predecessor v ph
    exact (play_reachable good (by unfold Hand.completeRounds; rw [rs]; exact full) gp).extend path
  | decision p =>
    have t := v.status.result
    simp [Hand.winner,Hand.liveTerms,ph] at t
    exact replay_opening v t.2.1.1.2 (.inr ⟨p,ph⟩)

private theorem full_reachable {h : Hand}
    (v : Valid h) (full : h.completeRounds) (norm : h.normalize = h) :
    ∃ t, Dealt t ∧ t.normalize = h := by
  cases win : h.winner with
  | none => exact ⟨h,live_reachable v full win,norm⟩
  | some w =>
    have done : h.phase = .done w := by
      cases ph : h.phase <;> simp [Hand.winner,ph] at win
      rw [win]
    cases verd : h.verdict with
    | none =>
      obtain ⟨i,ph,last,p,a,t,good,step,eq⟩ := terminal_action_predecessor v done verd
      have live := (accepted step).1
      have openHand : (terminalRewind h w i ph last).winner = none := by
        cases ph <;> simp [Hand.winner,Hand.actor,terminalRewind] at live ⊢
      exact ⟨t,(live_reachable good full openHand).extend (.single step),eq.trans norm⟩
    | some q =>
      have same : q = w := by
        have s := v.status.result
        simp [win,Hand.finishedTerms,verd] at s
        exact s.1.1.1.2
      subst q
      have clear : h.stake = .one → h.last = none := by
        intro one
        have k := congrArg Hand.last norm
        simpa [Hand.normalize,one,done] using k.symm
      obtain ⟨i,last,live,terms,close,lead,early⟩ := terminal_round_score v done verd clear
      let x := terminalRewind h w i .play last
      have ne : h.rounds ≠ [] := by intro nil; simp [Hand.verdict,nil,outcome] at verd
      obtain ⟨g,good,gp,all,_,p,a,step⟩ := undo_reply (h := x)
        ⟨v.board.chain,v.board.turn,v.board.up⟩ v.count v.unique full rfl live terms lead ne early
      have final : x.settle = h := by
        unfold Hand.settle
        rw [show x.verdict = some w from verd]
        exact close
      rw [final] at step
      exact ⟨h,(play_reachable good all gp).extend (.single step),norm⟩

private theorem normalize_twice {h : Hand} (v : Valid h) :
    h.normalize.normalize = h.normalize := by
  have u := (restored.mp (roundtrip v).1).2.1.unique
  have eq := hands_normal u
  have last : h.normalize.normalize.last = h.normalize.last := by
    by_cases k : h.stake = .one <;> cases ph : h.phase <;> cases e : h.last <;> simp [Hand.normalize,ph,e,k]
  change {h.normalize with hands := h.normalize.normalize.hands, last := h.normalize.normalize.last} = _
  rw [eq,last]

/-- A replayed hand agrees with the imported hand field for field after
normalization and filling only empty round records. -/
def Expands (actual imported : Hand) : Prop :=
  ∃ rs, Fills imported.rounds rs ∧ actual.normalize = {imported.normalize with rounds := rs}

theorem valid_replay {h : Hand} (v : Valid h) :
    ∃ actual, Dealt actual ∧ Expands actual h := by
  obtain ⟨rs,f,valid,full⟩ := fill_hand v
  let g : Hand := {h with rounds := rs}
  have normValid : Valid g.normalize := (restored.mp (roundtrip valid).1).2.1
  obtain ⟨actual,run,eq⟩ := full_reachable
    normValid full (normalize_twice valid)
  exact ⟨actual,run,rs,f,eq⟩

theorem accepted_hand_replay {x : Export} {h : Hand} (ok : restore x = .ok h) :
    ∃ actual rs, Dealt actual ∧ Fills h.rounds rs ∧
      restore actual.save = .ok {h with rounds := rs} := by
  have v := (restored.mp ok).2.1
  have normalized : h.normalize = h := by
    have eq := (restored.mp ok).1
    have last : h.normalize.last = h.last := by
      rw [eq]
      by_cases k : x.hand.stake = .one <;> cases ph : x.hand.phase <;> cases l : x.hand.last <;> simp [Hand.normalize,ph,l,k]
    change {h with hands := h.normalize.hands, last := h.normalize.last} = _
    rw [hands_normal v.unique,last]
  obtain ⟨actual,run,rs,f,matchH⟩ := valid_replay v
  refine ⟨actual,rs,run,f,?_⟩
  obtain ⟨_,_,_,_,_,fresh,path⟩ := run
  rw [(roundtrip (path.valid fresh)).1,matchH,normalized]

private theorem trace_history {x y : Hand} {n : Nat} (tr : Trace x y n) :
    History (.seated x) (.seated y) n := by
  induction tr with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (.act (game_step.mpr ⟨_,_,rfl,rfl,step⟩)) ih

/-- Waiting snapshots require exact equality. Seated matches admit only
the two documented sources of representational loss. -/
inductive Reproduces : Game → Game → Prop
  | waiting (d s) : Reproduces (.waiting d s) (.waiting d s)
  | seated {a h} : Expands a h → Reproduces (.seated a) (.seated h)

/-- Every accepted match snapshot has an executable witness from a checked
starting score. Replay can only start a deal or submit actual player actions. -/
theorem accepted_snapshot_replay {x : SavedGame} {g : Game} (ok : loadGame x = .ok g) :
    ∃ d s commands actual, newGame d s = .ok (.waiting d s) ∧
      replay (.waiting d s) commands = .ok actual ∧ Reproduces actual g := by
  have good := (load_valid ok).1
  cases g with
  | waiting d s =>
    change validScores s = true at good
    refine ⟨d,s,[],_,?_,rfl,.waiting d s⟩
    simp [newGame,good,Pure.pure,Except.pure,Bind.bind,Except.bind]
  | seated h =>
    obtain ⟨a,⟨d,s,t,cs,live,v,n,path⟩,matchH⟩ := valid_replay (h := h) good
    have start : (Game.waiting d s).start t cs = .ok (.seated (deal d s t cs)) :=
      start_iff.mpr ⟨live,rfl,rfl,v⟩
    obtain ⟨commands,_,run⟩ := history_iff_replay.mp
      (History.cons (.start start) (trace_history path))
    refine ⟨d,s,commands,_,?_,run,.seated matchH⟩
    have scores : validScores s = true := by
      unfold champion at live
      split at live
      · contradiction
      split at live
      · contradiction
      simp [validScores]
      omega
    simp [newGame,scores,Pure.pure,Except.pure,Bind.bind,Except.bind]

end Truco.Engine
