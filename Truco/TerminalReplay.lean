import Truco.ScoreWitness
import Truco.Boundary
import Truco.Completeness

namespace Truco.Engine

/-- Undo the final award and restore a candidate phase, retaining the board. -/
def terminalRewind (h : Hand) (w : Seat) (prior : Nat) (ph : Phase) (last : Option Seat) : Hand :=
  { h with score := replace h.score w prior, phase := ph, last := last }

private theorem rewind_score_self (h : Hand) (w : Seat) (prior : Nat) (ph : Phase) (last : Option Seat) :
    (terminalRewind h w prior ph last).score w = prior := by simp [terminalRewind,replace]

private theorem rewind_score_other (h : Hand) (w : Seat) (prior : Nat) (ph : Phase) (last : Option Seat) :
    (terminalRewind h w prior ph last).score (!w) = h.score (!w) := by
  cases w <;> rfl

private theorem rewind_champion {h : Hand} {w : Seat} {prior : Nat} {ph : Phase} {last : Option Seat}
    (pre : prior < 12) (other : h.score (!w) < 12) :
    champion (terminalRewind h w prior ph last).score = none := by
  cases w <;> simp_all [terminalRewind,champion,replace,Nat.not_le.mpr pre,Nat.not_le.mpr other]

private theorem rewind_ordinary {h : Hand} {w : Seat} {prior : Nat} {ph : Phase} {last : Option Seat}
    (pre : prior < 11) (other : h.score (!w) < 11) :
    eleven (terminalRewind h w prior ph last).score = false := by
  cases w <;> simp [terminalRewind,eleven,replace] at * <;> omega

private theorem rewind_special {h : Hand} {w : Seat} {prior : Nat} {ph : Phase} {last : Option Seat}
    (special : h.score (!w) = 11 ∨ prior = 11) :
    eleven (terminalRewind h w prior ph last).score = true := by
  cases w <;> simp_all [terminalRewind,eleven,replace,or_comm]

private theorem rewind_decision {h : Hand} {w : Seat} {prior : Nat} {ph : Phase} {last : Option Seat}
    (pre : prior < 11) (other : h.score (!w) = 11) :
    chooser (terminalRewind h w prior ph last).score = some (!w) := by
  have ne : prior ≠ 11 := Nat.ne_of_lt pre
  cases w <;> simp_all [terminalRewind,chooser,replace]

private theorem rewind_valid {h : Hand} {w : Seat} {prior : Nat} {ph : Phase} {last : Option Seat}
    (v : Valid h) (pre : prior < 12) (other : h.score (!w) < 12)
    (live : (terminalRewind h w prior ph last).winner = none)
    (terms : (terminalRewind h w prior ph last).liveTerms = true) (verd : h.verdict = none) :
    Valid (terminalRewind h w prior ph last) := by
  refine ⟨⟨v.board.chain,v.board.turn,v.board.up⟩,⟨?_,?_⟩,v.count,v.unique⟩
  · intro p
    by_cases eq : p = w
    · subst p; simpa [rewind_score_self] using Nat.le_of_lt pre
    · have eq' : p = !w := by cases p <;> cases w <;> simp_all
      subst p; simpa [rewind_score_other] using Nat.le_of_lt other
  · rw [live]
    exact ⟨rewind_champion pre other,terms,verd⟩

private theorem rewind_close {h : Hand} {w : Seat} {prior : Nat} {ph : Phase} {last : Option Seat} {k : Stake}
    (done : h.phase = .done w) (award : min 12 (prior + k.points) = h.score w) :
    (terminalRewind h w prior ph last).close w k = {h with last := last} := by
  have s : replace (replace h.score w prior) w (h.score w) = h.score := by
    funext p
    by_cases e : p = w <;> simp [replace,e]
  simp [terminalRewind,Hand.close,replace,award] at *
  -- The two score updates replace the same entry.
  cases h
  simp_all [terminalRewind,Hand.close]

private theorem rewind_normalize {h : Hand} {w : Seat} {prior : Nat} {ph : Phase} {last : Option Seat} {k : Stake}
    (done : h.phase = .done w) (award : min 12 (prior + k.points) = h.score w)
    (same : h.stake = .one ∨ last = h.last) :
    ((terminalRewind h w prior ph last).close w k).normalize = h.normalize := by
  rw [rewind_close done award]
  rcases same with k|l
  · simp [Hand.normalize,done,k]
  · rw [l]

private theorem ordinary_play_rewind {h : Hand} {w : Seat} {prior : Nat}
    (accepted : h.terminalAccepted = true) (pre : prior < 11) (other : h.score (!w) < 11) :
    (terminalRewind h w prior .play (if h.stake = .one then none else h.last)).liveTerms = true := by
  have ordinary : eleven (terminalRewind h w prior .play (if h.stake = .one then none else h.last)).score = false :=
    rewind_ordinary pre other
  by_cases k : h.stake = .one
  · simp [Hand.liveTerms,terminalRewind,k,show eleven (replace h.score w prior) = false from ordinary]
  · have term : h.last.isSome = true ∧ h.openingAccepted = true := by
      simpa [Hand.terminalAccepted,k] using accepted
    simp [Hand.liveTerms,terminalRewind,k,Hand.openingAccepted,Hand.unplayed,Hand.cardTurn,Hand.leader,
      show eleven (replace h.score w prior) = false from ordinary]
    exact ⟨term.1,by simpa [Hand.openingAccepted,Hand.unplayed,Hand.cardTurn,Hand.leader] using term.2⟩

private theorem special_play_rewind {h : Hand} {w : Seat} {prior : Nat}
    (stake : h.stake = .three) (special : h.score (!w) = 11 ∨ prior = 11) :
    (terminalRewind h w prior .play none).liveTerms = true := by
  have elevenScore : eleven (replace h.score w prior) = true := rewind_special (ph := .play) (last := none) special
  simp [Hand.liveTerms,terminalRewind,elevenScore,stake]

private theorem finished_data {h : Hand} {w : Seat} (v : Valid h) (done : h.phase = .done w) :
    h.score (!w) < 12 ∧ h.finishedHistory w = true ∧
    (h.verdict.isNone || h.lead.isNone) = true ∧
    outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none := by
  have t := v.status.result
  simp only [Hand.winner,done,Hand.finishedTerms,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨t.1.1.1.1.2,t.2,t.1.1.2,Option.isNone_iff_eq_none.mp t.1.2⟩

private theorem direct_play_witness {h : Hand} {w : Seat}
    (v : Valid h)
    (history : (h.terminalAccepted = true ∧ h.ordinaryAward w h.stake = true) ∨
      (h.stake = .three ∧ h.last = none ∧ 3 ≤ h.score w ∧ (h.score (!w) = 11 ∨ h.score w = 12))) :
    ∃ prior last, prior < 12 ∧ (terminalRewind h w prior .play last).liveTerms = true ∧
      min 12 (prior + h.stake.points) = h.score w ∧ (h.stake = .one ∨ last = h.last) := by
  rcases history with ⟨accepted,ordinary⟩ | ⟨stake,last,points,caseEleven⟩
  · obtain ⟨other,prior,low,award⟩ := (ordinaryAward_iff h w h.stake (v.status.bound w)).mp ordinary
    refine ⟨prior,if h.stake = .one then none else h.last,by omega,
      ordinary_play_rewind accepted low other,award,?_⟩
    by_cases k : h.stake = .one <;> simp [k]
  · obtain ⟨prior,low,special,award⟩ := (elevenAward_iff h.score w (v.status.bound w)).mp ⟨points,caseEleven⟩
    exact ⟨prior,none,low,special_play_rewind stake special,by simpa [stake,Stake.points] using award,Or.inr last.symm⟩

/-- A resolved finish has a preceding score and accepted play phase.
The caller unwinds the last completed round before replaying its final card. -/
theorem terminal_round_score {h : Hand} {w : Seat} (v : Valid h) (done : h.phase = .done w)
    (verd : h.verdict = some w) (normalized : h.stake = .one → h.last = none) :
    ∃ prior last, let g := terminalRewind h w prior .play last
      champion g.score = none ∧ g.liveTerms = true ∧ g.close w g.stake = h ∧ h.lead = none ∧
      outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none := by
  obtain ⟨other,hist,lead,earlier⟩ := finished_data v done
  simp only [Hand.finishedHistory,Bool.or_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hist
  have direct : (h.terminalAccepted = true ∧ h.ordinaryAward w h.stake = true) ∨
      (h.stake = .three ∧ h.last = none ∧ 3 ≤ h.score w ∧ (h.score (!w) = 11 ∨ h.score w = 12)) := by
    rcases hist with ((d|f)|s)|e
    · exact Or.inl ⟨d.1.2,d.2⟩
    · simp [verd] at f
    · exact Or.inr ⟨s.1.1.1.2,Option.isNone_iff_eq_none.mp s.1.1.2,s.1.2,s.2⟩
    · have u := e.1.1.2
      simp only [Hand.unplayed,Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at u
      simp [Hand.verdict,u.1,outcome] at verd
  obtain ⟨prior,last,low,terms,award,same⟩ := direct_play_witness v direct
  have lastEq : last = h.last := by
    rcases same with k|same
    · -- The reconstructed ordinary play at stake one cannot contain a last raiser.
      simp [Hand.liveTerms,terminalRewind,k] at terms
      have lastNone : last = none := terms.2
      exact lastNone.trans (normalized k).symm
    · exact same
  refine ⟨prior,last,rewind_champion low other,terms,?_,?_,earlier⟩
  · change (terminalRewind h w prior .play last).close w h.stake = h
    rw [rewind_close done award,lastEq]
  · simpa [verd] using lead

/-- A finished board without a decided trick sequence has a valid predecessor
on the same board and a legal terminating action. The action reconstructs the
finished hand up to persistence normalization of the one-point last bidder. -/
theorem terminal_action_predecessor {h : Hand} {w : Seat} (v : Valid h)
    (done : h.phase = .done w) (verd : h.verdict = none) :
    ∃ (prior : Nat) (ph : Phase) (last : Option Seat) (p : Seat) (a : Action) (t : Hand),
      let g := terminalRewind h w prior ph last
      Valid g ∧ g.step p a = .ok t ∧ t.normalize = h.normalize := by
  obtain ⟨other,hist,_,_⟩ := finished_data v done
  simp only [Hand.finishedHistory,Bool.or_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hist
  have directCase (turn : h.terminalDirect w = true)
      (direct : (h.terminalAccepted = true ∧ h.ordinaryAward w h.stake = true) ∨
      (h.stake = .three ∧ h.last = none ∧ 3 ≤ h.score w ∧ (h.score (!w) = 11 ∨ h.score w = 12))) :
      ∃ (prior : Nat) (ph : Phase) (last : Option Seat) (p : Seat) (a : Action) (t : Hand),
        let g := terminalRewind h w prior ph last
        Valid g ∧ g.step p a = .ok t ∧ t.normalize = h.normalize := by
    obtain ⟨prior,last,low,terms,award,same⟩ := direct_play_witness v direct
    let g := terminalRewind h w prior .play last
    have vg : Valid g := rewind_valid v low other rfl terms verd
    have win : w = !h.cardTurn := by simpa [Hand.terminalDirect,verd] using turn
    refine ⟨prior,.play,last,h.cardTurn,.concede,g.close w h.stake,vg,?_,rewind_normalize done award same⟩
    exact (step_iff vg.unique).2 ⟨rfl,Move.stop w h.stake .concede (.inl ⟨rfl,rfl,win,rfl⟩)⟩
  rcases hist with ((d|f)|s)|e
  · exact directCase d.1.1 (.inl ⟨d.1.2,d.2⟩)
  · obtain ⟨prev,_,fold⟩ := List.any_eq_true.mp f.2
    simp only [Hand.terminalFold,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true_iff] at fold
    obtain ⟨loser,prior,low,award⟩ := (ordinaryAward_iff h w prev (v.status.bound w)).mp fold.2
    obtain ⟨target,ladder⟩ : ∃ target, prev.next = some target := by
      cases n : prev.next with
      | none => simp [n] at fold
      | some target => exact ⟨target,rfl⟩
    let offer : Offer := ⟨w,prev,target⟩
    let g := terminalRewind h w prior (.pending offer) (some w)
    have ordinary : eleven g.score = false := rewind_ordinary low loser
    have terms : g.liveTerms = true := by
      have parity := fold.1.1.1.2
      have openOK := fold.1.1.2
      have le := fold.1.1.1.1.1
      simp [g,terminalRewind,offer,Hand.liveTerms,Hand.cardTurn,Hand.leader,Hand.openingBidAllowed,
        Hand.unplayed,show eleven (replace h.score w prior) = false from ordinary,ladder,le]
      exact ⟨by simpa [Hand.cardTurn,Hand.leader] using parity,
        by simpa [Hand.openingBidAllowed,Hand.unplayed] using openOK⟩
    have vg : Valid g := rewind_valid v (by omega) other rfl terms verd
    have same : h.stake = .one ∨ some w = h.last := by
      rcases fold.1.2 with k|last
      · exact .inl k
      · exact .inr last.symm
    refine ⟨prior,.pending offer,some w,!w,.fold,g.close w prev,vg,?_,rewind_normalize done award same⟩
    exact (pending_answers offer (h := g) rfl).2.1
  · exact directCase s.1.1.1.1 (.inr ⟨s.1.1.1.2,Option.isNone_iff_eq_none.mp s.1.1.2,s.1.2,s.2⟩)
  · have stake := e.1.1.1
    have unplayed := e.1.1.2
    have awardBound : 1 ≤ h.score w := by
      have t := v.status.result
      simp only [Hand.winner,done,Hand.finishedTerms,Bool.and_eq_true,decide_eq_true_eq] at t
      simpa [stake,Stake.points] using t.1.1.1.1.1
    obtain ⟨prior,low,loser,award⟩ := (elevenFoldAward_iff h.score w).mp ⟨awardBound,e.1.2,e.2⟩
    let g := terminalRewind h w prior (.decision (!w)) none
    have choose : chooser g.score = some (!w) := rewind_decision low loser
    have terms : g.liveTerms = true := by
      simp [g,Hand.liveTerms,terminalRewind,stake,show chooser (replace h.score w prior) = some (!w) from choose]
      simpa [Hand.unplayed,Bool.and_eq_true] using unplayed
    have vg : Valid g := rewind_valid v (by omega) other rfl terms verd
    have award' : min 12 (prior + Stake.one.points) = h.score w := award
    refine ⟨prior,.decision (!w),none,!w,.foldEleven,g.close w .one,vg,?_,
      rewind_normalize done award' (.inl stake)⟩
    simpa using (eleven_answers (h := g) (p := !w) rfl).2

end Truco.Engine
