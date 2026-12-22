import Truco.Abbreviation
import Truco.Provenance

namespace Truco.Engine

/-- Only omitted pairs may be supplied. All other recorded data is fixed. -/
inductive Fills : List Round → List Round → Prop
  | nil : Fills [] []
  | cons {l w xs ys rs ss} : (xs = [] ∨ xs = ys) → Fills rs ss →
      Fills (⟨l,w,xs⟩ :: rs) (⟨l,w,ys⟩ :: ss)

private def cards (rs : List Round) := (rs.flatMap Round.plays).map Play.card

private def Clean (t : Card) (cs : List Held) :=
  (cs.map Held.id).Nodup ∧ (t :: cs.map Held.face).Nodup

private theorem exchange {t : Card} {xs ys : List Held} (p : xs.Perm ys) :
    Clean t xs → Clean t ys :=
  fun h => ⟨(p.map Held.id).nodup_iff.mp h.1, ((p.map Held.face).cons t).nodup_iff.mp h.2⟩

private theorem add_sum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a <;> simp_all [Nat.add_assoc]

private theorem fresh (ids : List String) : ∃ i, i ∉ ids := by
  let n := (ids.map String.length).sum
  refine ⟨String.mk (List.replicate (n+1) 'x'),fun mem => ?_⟩
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp mem
  have len : n = (a.map String.length).sum + (n+1 + (b.map String.length).sum) := by
    calc
      n = (ids.map String.length).sum := rfl
      _ = _ := by conv => lhs; rw [e]
                  simp [add_sum]
  omega

private theorem fillList (t : Card) (rs : List Round) (l : Seat) (outside : List Held)
    (ok : consistent t.rank l rs = true)
    (unique : Clean t (outside ++ cards rs))
    (limit : outside.length + 2 * rs.length ≤ 6) :
    ∃ ss, Fills rs ss ∧ consistent t.rank l ss = true ∧
      (∀ r ∈ ss, r.plays.length = 2) ∧ Clean t (outside ++ cards ss) ∧
      (cards ss).length = 2 * rs.length ∧
      (∀ lead, firstUp rs lead = true → firstUp ss lead = true) := by
  induction rs generalizing l outside with
  | nil => exact ⟨[],.nil,rfl,by simp,unique,rfl,fun _ u => u⟩
  | cons r rs ih =>
    rcases r with ⟨p,w,ps⟩
    simp only [consistent,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,good⟩,tail⟩ := ok
    simp only [List.length_cons] at limit
    cases ps with
    | nil =>
      change Clean t (outside ++ cards rs) at unique
      obtain ⟨ss,f,c,full,u,len,_⟩ := ih _ outside tail unique (by omega)
      let pool := outside ++ cards ss
      obtain ⟨i,hi⟩ := fresh (pool.map Held.id)
      obtain ⟨j,hj⟩ := fresh (i :: pool.map Held.id)
      simp only [List.mem_cons,not_or] at hj
      obtain ⟨a,b,ha,hb,ne,res⟩ := complete_pair t.rank (t :: pool.map Held.face)
        (by simp [pool,len]; omega) p w i j
      let x : Held := ⟨i,a⟩
      let y : Held := ⟨j,b⟩
      let pair : List Play := [⟨p,x,false⟩,⟨!p,y,false⟩]
      refine ⟨⟨p,w,pair⟩ :: ss,.cons (.inl rfl) f,?_,?_,?_,?_,?_⟩
      · simp only [consistent,pair,x,y,res,beq_self_eq_true,true_and,Bool.true_and]; exact c
      · intro r m
        rcases List.mem_cons.mp m with rfl|m
        · rfl
        · exact full r m
      · have clean : Clean t (x :: y :: pool) := by
          change Clean t pool at u
          unfold Clean at *
          simp [List.mem_cons] at ha hb
          simp [x,y,hi,hj,Ne.symm hj.1,ha,hb,ne,u.1]
          simp at u
          exact ⟨⟨Ne.symm ha.1,Ne.symm hb.1,u.2.1⟩,ha.2,hb.2,u.2.2⟩
        exact exchange ((List.perm_middle.trans (List.perm_middle.cons x)).symm) clean
      · change (x :: y :: cards ss).length = _
        simp only [List.length_cons,len]; omega
      · exact fun _ _ => rfl
    | cons a ps =>
      cases ps with
      | nil => contradiction
      | cons b ps =>
        cases ps with
        | cons => contradiction
        | nil =>
          change Clean t (outside ++ a.card :: b.card :: cards rs) at unique
          have move (z : List Held) : outside ++ a.card :: b.card :: z =
              (outside ++ [a.card,b.card]) ++ z := by simp
          rw [move] at unique
          obtain ⟨ss,f,c,full,u,len,_⟩ := ih _ _ tail unique (by simp; omega)
          refine ⟨⟨p,w,[a,b]⟩ :: ss,.cons (.inr rfl) f,?_,?_,?_,?_,fun _ up => up⟩
          · simp only [consistent,Bool.and_eq_true,beq_iff_eq] at good ⊢; exact ⟨⟨trivial,good⟩,c⟩
          · intro r m
            rcases List.mem_cons.mp m with rfl|m
            · rfl
            · exact full r m
          · rw [← move] at u; exact u
          · change (a.card :: b.card :: cards ss).length = _
            simp only [List.length_cons,len]; omega


theorem Fills.fields {rs ss : List Round} (f : Fills rs ss) :
    ss.length = rs.length ∧ ss.map Round.winner = rs.map Round.winner ∧
    ss.map Round.next = rs.map Round.next := by
  induction f with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ _ ih => simp [ih.1,ih.2.1,ih.2.2,Round.next]

private theorem status_fill {h : Hand} {ss : List Round} (v : Valid h) (f : Fills h.rounds ss) :
    Status {h with rounds := ss} := by
  obtain ⟨len,w,n⟩ := f.fields
  have empty : ss.isEmpty = h.rounds.isEmpty := by
    cases ss <;> cases e : h.rounds <;> simp [e] at len ⊢
  have lead : ss.getLast?.map Round.next = h.rounds.getLast?.map Round.next := by
    rw [← List.getLast?_map,n,List.getLast?_map]
  refine ⟨v.status.bound,?_⟩
  have result := v.status.result
  simp only [Hand.winner,Hand.liveTerms,Hand.finishedTerms,Hand.finishedHistory,
    Hand.terminalDirect,Hand.terminalAccepted,Hand.terminalFold,Hand.ordinaryAward,
    Hand.openingAccepted,Hand.openingBidAllowed,Hand.unplayed,Hand.cardTurn,Hand.leader,
    Hand.verdict,List.any_cons,List.any_nil,List.map_dropLast,empty,lead,w] at result ⊢
  exact result

private theorem outside_perm (h : Hand) :
    h.inventory.Perm ((h.hands true ++ h.hands false ++ h.lead.toList.map Play.card) ++
      cards h.rounds) := by
  simp only [Hand.inventory,Hand.plays,cards,List.map_append,List.append_assoc]
  exact (List.perm_append_comm.append_left _).append_left _

theorem fill_hand {h : Hand} (v : Valid h) :
    ∃ ss, Fills h.rounds ss ∧ Valid {h with rounds := ss} ∧
      (∀ r ∈ ss, r.plays.length = 2) := by
  have cnt := v.count true
  have cnt' := v.count false
  unfold Hand.count at cnt cnt'
  have bd : (h.hands true ++ h.hands false ++ h.lead.toList.map Play.card).length +
      2 * h.rounds.length ≤ 6 := by
    cases e : h.lead with
    | none => simp [e] at *; omega
    | some a => cases ep : a.player <;> simp [e,ep] at * <;> omega
  obtain ⟨ss,f,c,full,u,_,up⟩ := fillList _ _ _ _ v.board.chain
    (exchange (outside_perm h) v.unique) bd
  obtain ⟨len,_,n⟩ := f.fields
  refine ⟨ss,f,⟨⟨c,?_,up _ v.board.up⟩,status_fill v f,?_,?_⟩,full⟩
  · have lead := v.board.turn
    simp only [Hand.leader,← List.getLast?_map,n] at lead ⊢
    exact lead
  · intro q
    simpa only [Hand.count,len] using v.count q
  · exact exchange (outside_perm {h with rounds := ss}).symm u

end Truco.Engine
