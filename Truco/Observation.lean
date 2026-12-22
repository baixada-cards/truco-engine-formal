import Truco.Games

namespace Truco.Engine

/-- The table includes the current public phase and visible cards.
Only an observer's own cards may affect their menu. -/
def observe (h : Hand) (q : Seat) := (h.table, h.hands q, h.legal q)

theorem opponent_private (h : Hand) (q : Seat) (cs : List Held) :
    observe { h with hands := replace h.hands (!q) cs } q = observe h q := by
  have r : replace h.hands (!q) cs q = h.hands q := by cases q <;> rfl
  unfold observe
  congr 1
  simp only [r,Prod.mk.injEq,true_and]
  unfold Hand.legal Hand.choices Hand.menu
  cases q <;> simp [Hand.actor,Hand.cardTurn,Hand.leader,replace,bids]

theorem hidden_card (p : Seat) (c d : Held) (t : Rank) (x : Play) :
    Play.seen ⟨p,c,true⟩ = Play.seen ⟨p,d,true⟩ ∧
    comparePlays t ⟨p,c,true⟩ x = comparePlays t ⟨p,d,true⟩ x ∧
    comparePlays t x ⟨p,c,true⟩ = comparePlays t x ⟨p,d,true⟩ := ⟨rfl,rfl,rfl⟩

theorem visible_wins (p q : Seat) (c d : Held) (t : Rank) :
    comparePlays t ⟨p,c,true⟩ ⟨q,d,false⟩ = some q ∧
    comparePlays t ⟨p,c,false⟩ ⟨q,d,true⟩ = some p ∧
    comparePlays t ⟨p,c,true⟩ ⟨q,d,true⟩ = none := by
  simp [comparePlays,trick,visible]

/-- Earlier hidden cards remain hidden when the next card is played. -/
theorem public_history (h : Hand) (p : Seat) (c : Held) (d : Bool) :
    (h.put p c d).plays.map Play.seen =
      h.plays.map Play.seen ++ [(p, if d then none else some c.face)] := by
  rw [(put_fields h p c d).2.1,List.map_append]
  rfl

theorem hidden_lead (h : Hand) (p : Seat) (c d : Held) :
    observe { h with lead := some ⟨p,c,true⟩ } (!p) =
    observe { h with lead := some ⟨p,d,true⟩ } (!p) := by
  simp [observe,Hand.table,Hand.plays,Hand.publicView,Hand.publicLast,Hand.actor,Hand.cardTurn,Hand.leader,
    Hand.legal,Hand.choices,Hand.menu,bids,Play.seen]

private theorem appended (l : List Round) (r : Round) : (l ++ [r]).isEmpty = false := by
  cases l <;> rfl

private theorem hidden_observation (h : Hand) (p : Seat) (c d : Held) :
    (h.put p c true).publicView = (h.put p d true).publicView ∧
    (h.put p c true).legal (!p) = (h.put p d true).legal (!p) := by
  cases l : h.lead with
  | none =>
    simp [Hand.put,l,Hand.publicView,Hand.publicLast,Hand.actor,Hand.cardTurn,Hand.leader,Play.seen,
      Hand.legal,Hand.choices,Hand.menu,bids,replace]
  | some x =>
    let winner := comparePlays h.turnup.rank x ⟨p,c,true⟩
    let answer := outcome (!h.dealer) (h.rounds.map Round.winner ++ [winner])
    have same : comparePlays h.turnup.rank x ⟨p,d,true⟩ = winner := rfl
    cases e : answer <;> unfold answer at e <;>
      simp only [Hand.put,l,Hand.resolve,Hand.verdict,List.map_append,List.map_cons,List.map_nil,
        same,show comparePlays h.turnup.rank x ⟨p,c,true⟩ = winner from rfl,e] <;>
      simp [Hand.close,Hand.publicView,Hand.publicLast,Hand.actor,Hand.cardTurn,Hand.leader,Round.next,
        List.getLast?_append,appended,Hand.legal,Hand.choices,Hand.menu,bids,replace]

/-- Covers both leading and replying, including when the hidden play ends
the hand. It says nothing about the player's own, now different, hand. -/
theorem hidden_choice (h : Hand) (p : Seat) (c d : Held) :
    observe (h.put p c true) (!p) = observe (h.put p d true) (!p) := by
  obtain ⟨v,l⟩ := hidden_observation h p c d
  simp only [observe,Hand.table,(put_fields h p c true).2.2.1,
    (put_fields h p d true).2.2.1,public_history,v,l,(put_fields h p c true).1,
    (put_fields h p d true).1]
  cases p <;> rfl

end Truco.Engine
