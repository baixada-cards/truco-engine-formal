import Truco.Fill
import Truco.Completeness

namespace Truco.Engine

/-- Return one recorded card to the front of the player's hand. -/
def Hand.returnCard (h : Hand) (a : Play) (rs : List Round) (lead : Option Play) : Hand :=
  {h with rounds := rs,lead,hands := replace h.hands a.player (a.card :: h.hands a.player)}

private theorem unplay {h g : Hand} {a : Play}
    (hands : g.hands = replace h.hands a.player (a.card :: h.hands a.player))
    (ps : h.plays = g.plays ++ [a]) (t : g.turnup = h.turnup) (u : h.distinct) : g.distinct := by
  have perm : g.inventory.Perm h.inventory := by
    unfold Hand.inventory
    rw [hands,ps,List.map_append,← List.append_assoc]
    apply List.Perm.trans _ (List.perm_append_singleton a.card _).symm
    cases e : a.player <;> simp [replace,← List.append_assoc]
    exact List.perm_middle.append_right _
  unfold Hand.distinct
  rw [t]
  exact ⟨(perm.map Held.id).nodup_iff.mpr u.1,((perm.map Held.face).cons _).nodup_iff.mpr u.2⟩

private theorem undo_hands (f : Hands) (a : Play) :
    let g := replace f a.player (a.card :: f a.player)
    replace g a.player ((g a.player).erase a.card) = f := by
  funext q
  by_cases eq : q = a.player <;> simp [replace,eq]

private theorem replay_card {g : Hand} (a : Play) (u : g.distinct) (ph : g.phase = .play)
    (turn : g.cardTurn = a.player) (held : a.card ∈ g.hands a.player)
    (up : a.down = true → g.rounds ≠ []) :
    g.step a.player (.card a.card.id a.down) = .ok (g.put a.player a.card a.down) :=
  (step_iff u).mpr ⟨by simp [Hand.actor,ph,turn],.put _ _ ph turn held up⟩

private theorem scores_bound {s : Scores} (live : champion s = none) : ∀ q, s q ≤ 12 := by
  unfold champion at live
  split at live
  · contradiction
  split at live
  · contradiction
  intro q
  cases q <;> omega

private theorem played_terms {h g : Hand} (ph : h.phase = .play) (terms : h.liveTerms = true)
    (gp : g.phase = .play) (score : g.score = h.score) (stake : g.stake = h.stake)
    (last : g.last = h.last) (started : g.unplayed = false) : g.liveTerms = true := by
  simp only [Hand.liveTerms,ph,gp,score,stake,last,Hand.openingAccepted,started] at terms ⊢
  by_cases k : h.stake = .one <;> split at terms <;> simp_all

theorem undo_lead {h : Hand} (v : Valid h) (ph : h.phase = .play)
    (full : h.completeRounds) (prior : h.rounds ≠ []) (a : Play) (e : h.lead = some a) :
    ∃ g : Hand, Valid g ∧ g.phase = .play ∧ g.completeRounds ∧ g.rounds = h.rounds ∧
      g.lead = none ∧ g.step a.player (.card a.card.id a.down) = .ok h := by
  let g := h.returnCard a h.rounds none
  have u : g.distinct := unplay (h := h) (a := a) rfl (by simp [Hand.plays,g,Hand.returnCard,e]) rfl v.unique
  have turn := v.board.turn
  simp [e] at turn
  have actor : g.cardTurn = a.player := turn.symm
  have ok := replay_card a u (show g.phase = .play from ph) actor
    (by simp [g,Hand.returnCard,replace]) (fun _ => prior)
  have same : g.put a.player a.card a.down = h := by
    simp only [Hand.put,g,Hand.returnCard,undo_hands]
    rw [← e]
  rw [same] at ok
  obtain ⟨live,terms,verdict⟩ := status_live v.status
    (show h.actor = some h.cardTurn by simp [Hand.actor,ph])
  have up : firstUp g.rounds g.lead = true := by
    have up := v.board.up
    cases r : h.rounds <;> simp [r,g,Hand.returnCard,firstUp] at prior up ⊢
    exact up
  have started : g.unplayed = false := by simp [Hand.unplayed,g,Hand.returnCard,prior]
  refine ⟨g,⟨⟨v.board.chain,rfl,up⟩,⟨v.status.bound,?_⟩,
    fun p => (counts_preserved ok p).symm.trans (v.count p),u⟩,ph,full,rfl,rfl,ok⟩
  have gp : g.phase = .play := ph
  simp only [Hand.winner,gp]
  exact ⟨live,played_terms ph terms gp rfl rfl rfl started,verdict⟩

private theorem split_chain (t : Rank) (first : Seat) (rs : List Round) (r : Round)
    (ch : consistent t first (rs ++ [r]) = true) :
    consistent t first rs = true ∧ consistent t ((rs.getLast?.map Round.next).getD first) [r] = true := by
  induction rs generalizing first with
  | nil => exact ⟨rfl,ch⟩
  | cons a rs ih =>
    simp only [List.cons_append,consistent,Bool.and_eq_true] at ch
    obtain ⟨prefixOk,finalOk⟩ := ih _ ch.2
    refine ⟨by simp only [consistent,Bool.and_eq_true]; exact ⟨ch.1,prefixOk⟩,?_⟩
    cases rs with
    | nil => exact finalOk
    | cons => simpa [List.getLast?_cons] using finalOk

def Hand.settle (h : Hand) : Hand :=
  match h.verdict with
  | none => h
  | some w => h.close w h.stake

private theorem split_plays (ps : List Play) (two : ps.length = 2) :
    ∃ a b, ps = [a,b] := by
  match ps with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _::_::_::_ => simp at two

/-- Reconstruct the state just before the last reply, including the case
where that reply automatically closes the hand. -/
theorem undo_reply {h : Hand} (board : Board h) (count : ∀ p, h.count p = 3)
    (unique : h.distinct) (full : h.completeRounds) (ph : h.phase = .play)
    (live : champion h.score = none) (terms : h.liveTerms = true)
    (lead : h.lead = none) (prior : h.rounds ≠ [])
    (early : outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none) :
    ∃ g : Hand, Valid g ∧ g.phase = .play ∧ g.completeRounds ∧
      g.rounds.length + 1 = h.rounds.length ∧ ∃ p a, g.step p a = .ok h.settle := by
  obtain ⟨rs,r,e⟩ : ∃ rs r, h.rounds = rs ++ [r] := by
    exact ⟨_,_,(List.dropLast_concat_getLast prior).symm⟩
  obtain ⟨a,b,pair⟩ := split_plays _ (full r (by simp [e]))
  have chain := board.chain
  rw [e] at chain
  obtain ⟨ok,z⟩ := split_chain _ _ _ _ chain
  let g := h.returnCard b rs (some a)
  have final : consistent h.turnup.rank g.leader [r] = true := z
  simp only [consistent,pair,Bool.and_eq_true,beq_iff_eq] at final
  obtain ⟨⟨leader,⟨⟨pa,pb⟩,res⟩⟩,_⟩ := final
  have u : g.distinct := unplay (h := h) (a := b) rfl
    (by simp [Hand.plays,g,Hand.returnCard,e,pair,lead]) rfl unique
  have turn : g.cardTurn = b.player := by change (!a.player) = _; rw [pa,pb]
  have face : rs = [] → a.down = false ∧ b.down = false := by
    intro nil
    have q := board.up
    simpa [firstUp,e,nil,pair] using q
  have step := replay_card b u (show g.phase = .play from ph) turn
    (by simp [g,Hand.returnCard,replace]) (fun down nil => by
      have := (face nil).2; simp [down] at this)
  have round : Round.mk g.leader (comparePlays h.turnup.rank a b) [a,b] = r := by
    rw [← leader,res,← pair]
  have same : g.put b.player b.card b.down = h.settle := by
    let x := {g with hands := h.hands}
    have xeq : {g with hands := replace g.hands b.player ((g.hands b.player).erase b.card)} = x := by
      simp only [g,Hand.returnCard,undo_hands,x]
    have played : g.put b.player b.card b.down = x.resolve a b := by
      change Hand.resolve {g with hands := replace g.hands b.player ((g.hands b.player).erase b.card)} a b = _
      rw [xeq]
    rw [played]
    have fin : {x with rounds := x.rounds ++ [⟨x.leader,comparePlays x.turnup.rank a b,[a,b]⟩],lead := none} = h := by
      change {x with rounds := rs ++ [Round.mk g.leader (comparePlays h.turnup.rank a b) [a,b]],lead := none} = _
      rw [round,← e,← lead]
      rfl
    unfold Hand.resolve
    dsimp only
    rw [fin]
    unfold Hand.settle; cases h.verdict <;> rfl
  rw [same] at step
  have gp : g.phase = .play := ph
  have vg : Valid g := by
    refine ⟨⟨ok,?_,?_⟩,⟨scores_bound live,?_⟩,?_,u⟩
    · change (a.player == g.leader) = true
      simp [pa,leader]
    · change firstUp rs (some a) = true
      have up := board.up
      cases er : rs with
      | nil => simp [firstUp,(face er).1]
      | cons => simpa [firstUp,e,er] using up
    · simp only [Hand.winner,gp]
      refine ⟨live,played_terms ph terms gp rfl rfl rfl (by simp [Hand.unplayed,g,Hand.returnCard]),?_⟩
      rw [e,List.dropLast_concat] at early
      exact early
    · intro p
      rw [← counts_preserved step]
      unfold Hand.settle
      split <;> exact count p
  refine ⟨g,vg,gp,?_,?_,_,_,step⟩
  · intro y mem
    exact full y (by rw [e]; exact List.mem_append_left _ mem)
  · change rs.length + 1 = _
    simp [e]

end Truco.Engine
