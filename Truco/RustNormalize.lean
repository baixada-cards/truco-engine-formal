import Truco.Boundary

/-! Reviewed typed model of validation.rs::normalize_state and player_hand_mut.
Seat and stake conversion precede this model; its current round has at most one
played card. The model retains the Rust order of checking the first matching
card and then removing it. -/
namespace Truco.RustExtracted
open Engine

def retainCheck (played : Held) : List Held → Except Error (List Held)
  | [] => .ok []
  | c :: cs =>
    if c.id = played.id then
      if c = played then .ok cs else .error .invalidState
    else (retainCheck played cs).map (c :: ·)

def positionRemove (played : Held) (xs : List Held) : Except Error (List Held) :=
  match xs.findIdx? (·.id == played.id) with
  | none => .ok xs
  | some i =>
    if xs[i]? = some played then .ok (xs.eraseIdx i) else .error .invalidState

def normalizeLast (h : Hand) : Option Seat :=
  let pending := match h.phase with
    | .pending o => some o.bySeat
    | _ => none
  let supplied := if h.last.isNone then pending else h.last
  if h.stake = .one && pending.isNone then none else supplied

def normalizeTyped (h : Hand) : Except Error Hand := do
  let last := normalizeLast h
  match h.lead with
  | none => return { h with last }
  | some a =>
    let hand ← retainCheck a.card (h.hands a.player)
    return { h with last, hands := replace h.hands a.player hand }

end Truco.RustExtracted

namespace Truco.RustEquivalence
open Engine RustExtracted

/-- The recursive list model is exactly the typed position/index/remove
implementation in the checked Rust function. -/
theorem retainCheck_position (played : Held) (xs : List Held) :
    retainCheck played xs = positionRemove played xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    by_cases eq : c.id = played.id
    · simp [retainCheck,positionRemove,List.findIdx?_cons,eq]
    · rw [retainCheck]
      simp only [eq,↓reduceIte,ih,positionRemove,List.findIdx?_cons,beq_eq_false_iff_ne.mpr eq]
      cases pos : cs.findIdx? (·.id == played.id) with
      | none => simp [pos,Except.map]
      | some i =>
        by_cases same : cs[i]? = some played <;>
          simp [same,pos,Except.map]

/-- The first matching card is removed in list order, just as Rust's
position/remove pair does. -/
theorem retainCheck_result (played : Held) (xs ys : List Held)
    (ok : retainCheck played xs = .ok ys) :
    ys = xs.eraseP (·.id == played.id) := by
  induction xs generalizing ys with
  | nil => simpa [retainCheck] using ok.symm
  | cons c cs ih =>
    by_cases idEq : c.id = played.id
    · simp [retainCheck,idEq] at ok ⊢
      split at ok <;> simp_all
    · simp [retainCheck,idEq] at ok ⊢
      cases e : retainCheck played cs with
      | error err => simp [e,Except.map] at ok
      | ok zs =>
        simp [e,Except.map] at ok
        rw [← ok,ih _ e]

private theorem retainCheck_all (played : Held) (xs : List Held)
    (consistent : ∀ c ∈ xs, c.id = played.id → c.face = played.face) :
    retainCheck played xs = .ok (xs.eraseP (·.id == played.id)) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    by_cases idEq : c.id = played.id
    · have cardEq : c = played := by
        have face := consistent c (by simp) idEq
        cases c; cases played; simp_all
      simp [retainCheck,idEq,cardEq]
    · have rest : ∀ d ∈ cs, d.id = played.id → d.face = played.face := by
        intro d m eq
        exact consistent d (List.mem_cons_of_mem _ m) eq
      simp [retainCheck,idEq,ih rest,Except.map]

private theorem retainCheck_no_duplicate (played : Held) (xs : List Held)
    (ok : retainCheck played xs = .ok (xs.eraseP (·.id == played.id)))
    (noDup : ∀ c ∈ xs.eraseP (·.id == played.id), c.id ≠ played.id) :
    ∀ c ∈ xs, c.id = played.id → c.face = played.face := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    by_cases idEq : c.id = played.id
    · have cardEq : c = played := by
        simpa [retainCheck,idEq] using ok
      have tail := noDup
      simp [idEq] at tail
      intro x m eq
      rcases List.mem_cons.mp m with rfl | rest
      · rw [cardEq]
      · exact False.elim (tail x rest eq)
    · have tailOk : retainCheck played cs = .ok (cs.eraseP (·.id == played.id)) := by
        simp [retainCheck,idEq] at ok
        cases e : retainCheck played cs with
        | error err => simp [e,Except.map] at ok
        | ok zs => simp [e,Except.map] at ok ⊢; exact ok
      have tailNoDup : ∀ c ∈ cs.eraseP (·.id == played.id), c.id ≠ played.id := by
        intro x m
        apply noDup x
        simp [idEq,m]
      intro x m eq
      rcases List.mem_cons.mp m with rfl | rest
      · exact False.elim (idEq eq)
      · exact ih tailOk tailNoDup x rest eq

private theorem normalize_last (h : Hand) : normalizeLast h = h.normalize.last := by
  cases ph : h.phase <;> cases l : h.last <;> cases k : h.stake <;>
    simp [normalizeLast,Hand.normalize,ph,l,k]

theorem normalize_result {h z : Hand} (ok : normalizeTyped h = .ok z) :
    z = h.normalize := by
  cases l : h.lead with
  | none =>
    simp [normalizeTyped,l,Pure.pure,Except.pure] at ok
    rw [← ok,normalize_last]
    simp [Hand.normalize,l]
  | some a =>
    simp [normalizeTyped,l,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
    cases e : retainCheck a.card (h.hands a.player) with
    | error err => simp [e] at ok
    | ok cs =>
      simp [e] at ok
      rw [← ok,retainCheck_result _ _ _ e,normalize_last]
      simp [Hand.normalize,l]

/-- Validating every retained matching id in Lean is at least as strict as
Rust's first-match check. -/
theorem normalize_if_consistent (h : Hand) (consistent : h.leadConsistent = true) :
    normalizeTyped h = .ok h.normalize := by
  cases l : h.lead with
  | none => simp [normalizeTyped,l,normalize_last,Hand.normalize,Pure.pure,Except.pure]
  | some a =>
    have all : ∀ c ∈ h.hands a.player, c.id = a.card.id → c.face = a.card.face := by
      simp [Hand.leadConsistent,l,List.all_eq_true] at consistent
      intro c m eq
      exact (consistent c m).resolve_left (by simp [eq])
    simp [normalizeTyped,l,retainCheck_all _ _ all,Hand.normalize,normalizeLast,Bind.bind,Except.bind,Pure.pure,Except.pure]
    cases ph : h.phase <;> cases last : h.last <;> cases k : h.stake <;> simp [ph,last,k]

private theorem normalized_no_duplicate (h : Hand) (a : Play) (l : h.lead = some a)
    (unique : h.normalize.distinct) :
    ∀ c ∈ (h.hands a.player).eraseP (·.id == a.card.id), c.id ≠ a.card.id := by
  have sep := unique.1
  simp only [Hand.normalize,Hand.inventory,Hand.plays,l,List.map_append,List.Nodup,List.pairwise_append] at sep
  intro c m eq
  apply sep.2.2 c.id ?_ a.card.id ?_ eq
  · cases q : a.player
    · exact List.mem_append_right _ (List.mem_map_of_mem (by simpa [replace,q] using m))
    · exact List.mem_append_left _ (List.mem_map_of_mem (by simpa [replace,q] using m))
  · simp

/-- A second matching id, even if Rust looked only at the first, would remain
after normalization and violate the unique private ids check. Consequently
the two guards agree whenever the normalized shape is accepted. -/
theorem normalized_shape_equivalence (h : Hand) :
    (normalizeTyped h = .ok h.normalize ∧ h.normalize.shape = true) ↔
      h.leadConsistent = true ∧ h.normalize.shape = true := by
  constructor
  · rintro ⟨ok,shape⟩
    refine ⟨?_,shape⟩
    cases l : h.lead with
    | none => simp [Hand.leadConsistent,l]
    | some a =>
      have unique := (shape_iff.mp shape).2.2.2
      have noDup := normalized_no_duplicate h a l unique
      have ret : retainCheck a.card (h.hands a.player) =
          .ok ((h.hands a.player).eraseP (·.id == a.card.id)) := by
        cases e : retainCheck a.card (h.hands a.player) with
        | error err => simp [normalizeTyped,l,e,Bind.bind,Except.bind] at ok
        | ok cs => rw [retainCheck_result _ _ _ e]
      have all := retainCheck_no_duplicate a.card _ ret noDup
      simp [Hand.leadConsistent,l,List.all_eq_true]
      intro c m
      by_cases eq : c.id = a.card.id
      · exact Or.inr (all c m eq)
      · exact Or.inl eq
  · rintro ⟨consistent,shape⟩
    exact ⟨normalize_if_consistent h consistent,shape⟩

private theorem retainCheck_error (played : Held) (xs : List Held) (err : Error)
    (bad : retainCheck played xs = .error err) : err = .invalidState := by
  induction xs with
  | nil => simp [retainCheck] at bad
  | cons c cs ih =>
    by_cases idEq : c.id = played.id
    · simp [retainCheck,idEq] at bad
      split at bad <;> simp_all
    · simp [retainCheck,idEq] at bad
      cases e : retainCheck played cs with
      | error err' =>
        apply ih
        simpa [e,Except.map] using bad
      | ok ys => simp [e,Except.map] at bad

private theorem normalize_error (h : Hand) (err : Error)
    (bad : normalizeTyped h = .error err) : err = .invalidState := by
  cases l : h.lead with
  | none => simp [normalizeTyped,l,Pure.pure,Except.pure] at bad
  | some a =>
    cases c : retainCheck a.card (h.hands a.player) with
    | error err' =>
      simp [normalizeTyped,l,c,Bind.bind,Except.bind] at bad
      rw [← bad]
      exact retainCheck_error _ _ _ c
    | ok ys => simp [normalizeTyped,l,c,Bind.bind,Except.bind,Pure.pure,Except.pure] at bad

/-- This plugs into any normalized validator which gives InvalidInitialState
on failed shape checks, so the different pre-normalization guards have the
same final error and successful output. -/
theorem normalize_before_shape {α : Type} (h : Hand) (validate : Hand → Except Error α)
    (invalid : ∀ z, z.shape ≠ true → validate z = .error .invalidState) :
    (normalizeTyped h).bind validate =
      if h.leadConsistent then validate h.normalize else .error .invalidState := by
  by_cases consistent : h.leadConsistent = true
  · simp [consistent,normalize_if_consistent h consistent,Except.bind]
  · cases n : normalizeTyped h with
    | error err =>
      simp [consistent,n,Except.bind,normalize_error h err n]
    | ok z =>
      have eq := normalize_result n
      subst z
      have noShape : h.normalize.shape ≠ true := by
        intro shape
        exact consistent ((normalized_shape_equivalence h).mp ⟨n,shape⟩).1
      simp [consistent,n,Except.bind,invalid _ noShape]

end Truco.RustEquivalence
