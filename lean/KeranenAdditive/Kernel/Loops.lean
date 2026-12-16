module

public import KeranenAdditive.Kernel.Bridge

@[expose] public section

/-!
# What the chunk loops check

A passing chunk check gives, for every required target, a record whose check passes.
-/

set_option linter.unusedSimpArgs false
namespace KeranenAdditive.Kern
open KeranenAdditive V4

/-! ### Closure records -/

/-- An evaluated option of a closure record. -/
def item (V0 V1 V2 V3 κ f : Nat) : Nat × Nat × Nat × Nat :=
  (evalP V0 V1 V2 V3 κ (f % 2 ^ 27), maskP (evalP V0 V1 V2 V3 κ (f % 2 ^ 27)), f / 2 ^ 27 % 4, f / 2 ^ 29)

theorem tgo_spec {V0 V1 V2 V3 κ : Nat} : ∀ (fs : List Nat) (acc : List (Nat × Nat × Nat × Nat)),
    tgo V0 V1 V2 V3 κ fs acc = true →
    ∃ L, tfinal κ L = true ∧ ∀ x ∈ L, x ∈ acc ∨ ∃ f, x = item V0 V1 V2 V3 κ f := by
  intro fs
  induction fs with
  | nil => intro acc h; exact ⟨acc, h, fun x hx => Or.inl hx⟩
  | cons f fs ih =>
    intro acc h
    simp only [tgo, force_eq] at h
    obtain ⟨L, hL, hmem⟩ := ih _ h
    refine ⟨L, hL, fun x hx => ?_⟩
    rcases hmem x hx with h' | h'
    · rcases List.mem_cons.mp h' with h'' | h''
      · exact Or.inr ⟨f, h''⟩
      · exact Or.inl h''
    · exact Or.inr h'

theorem targetOK_spec {V0 V1 V2 V3 κ rec : Nat} (h : targetOK V0 V1 V2 V3 κ rec = true) :
    ∃ L, tfinal κ L = true ∧ ∀ x ∈ L, ∃ f, x = item V0 V1 V2 V3 κ f := by
  obtain ⟨L, hL, hmem⟩ := tgo_spec _ [] h
  exact ⟨L, hL, fun x hx => (hmem x hx).resolve_left (by simp)⟩

theorem tfinal_spec {κ : Nat} {L : List (Nat × Nat × Nat × Nat)} (h : tfinal κ L = true) :
    (∀ x ∈ L, okP x.1 = 1) ∧ orAll (L.map (·.2.1)) = FULL ∧
    ∀ x ∈ L, needAlt x.1 = false ∨
      (x.2.2.1 = 1 ∧ liftOK (eP x.1 0 + 64) (eP x.1 1 + 64) (eP x.1 2 + 64) (eP x.1 3 + 64) κ x.2.2.2
        (neP x.1) = true) ∨
      (x.2.2.1 = 2 ∧ excN (eP x.1 0 + 64) (eP x.1 1 + 64) (eP x.1 2 + 64) (eP x.1 3 + 64) = true) := by
  simp only [tfinal, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨_, hok⟩, hfull⟩, halt⟩ := h
  exact ⟨hok, hfull, fun x hx => by
    rcases halt x hx with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)⟩

theorem ctxGo_succ (ri j V0 V1 V2 V3 : Nat) (cont : List Nat → Bool) (n κ : Nat) (data : List Nat) :
    ctxGo ri j V0 V1 V2 V3 cont (n + 1) κ data =
      (force κ fun κ =>
        if inFN (rhoOf ri + 85 * j) κ then
          match data with
          | [] => false
          | rec :: rest =>
            if targetOK V0 V1 V2 V3 κ rec then ctxGo ri j V0 V1 V2 V3 cont n (κ + 1) rest else false
        else ctxGo ri j V0 V1 V2 V3 cont n (κ + 1) data) := rfl

theorem ctxGo_spec {ri j V0 V1 V2 V3 : Nat} {cont : List Nat → Bool} :
    ∀ (n κ0 : Nat) (data : List Nat), ctxGo ri j V0 V1 V2 V3 cont n κ0 data = true →
    (∀ κ, κ0 ≤ κ → κ < κ0 + n → inFN (rhoOf ri + 85 * j) κ = true →
      ∃ rec, targetOK V0 V1 V2 V3 κ rec = true) ∧ ∃ rest, cont rest = true := by
  intro n
  induction n with
  | zero => intro κ0 data h; exact ⟨fun κ h1 h2 => absurd h2 (by omega), data, h⟩
  | succ n ih =>
    intro κ0 data h
    rw [ctxGo_succ, force_eq] at h
    by_cases hin : inFN (rhoOf ri + 85 * j) κ0 = true
    · rw [if_pos hin] at h
      match data, h with
      | rec :: rest, h =>
        simp only at h
        by_cases ht : targetOK V0 V1 V2 V3 κ0 rec = true
        · rw [if_pos ht] at h
          obtain ⟨h1, h2⟩ := ih _ _ h
          refine ⟨fun κ hκ1 hκ2 hκ3 => ?_, h2⟩
          by_cases hk : κ = κ0
          · exact ⟨rec, hk ▸ ht⟩
          · exact h1 κ (by omega) (by omega) hκ3
        · rw [if_neg ht] at h; exact absurd h (by simp)
    · rw [if_neg hin] at h
      obtain ⟨h1, h2⟩ := ih _ _ h
      refine ⟨fun κ hκ1 hκ2 hκ3 => ?_, h2⟩
      by_cases hk : κ = κ0
      · subst hk; exact absurd hκ3 hin
      · exact h1 κ (by omega) (by omega) hκ3

theorem closGo_succ (ri n j : Nat) (data : List Nat) :
    closGo ri (n + 1) j data =
      (force j fun j =>
        force (repN ri j 0) fun V0 => force (repN ri j 1) fun V1 =>
        force (repN ri j 2) fun V2 => force (repN ri j 3) fun V3 =>
        if repOK ri j then ctxGo ri j V0 V1 V2 V3 (closGo ri n (j + 1)) 64 0 data else false) := rfl

/-- A passing closure loop: every class of the range has a correct representative, and every context
  in `F` of it a record whose check passes. -/
theorem closGo_spec {ri : Nat} : ∀ (n j : Nat) (data : List Nat), closGo ri n j data = true →
    ∀ j', j ≤ j' → j' < j + n → repOK ri j' = true ∧
      ∀ κ, κ < 64 → inFN (rhoOf ri + 85 * j') κ = true →
        ∃ rec, targetOK (repN ri j' 0) (repN ri j' 1) (repN ri j' 2) (repN ri j' 3) κ rec = true := by
  intro n
  induction n with
  | zero => intro j data _ j' h1 h2; exact absurd h2 (by omega)
  | succ n ih =>
    intro j data h j' h1 h2
    rw [closGo_succ] at h
    simp only [force_eq] at h
    by_cases hr : repOK ri j = true
    · rw [if_pos hr] at h
      obtain ⟨hc, rest, hrest⟩ := ctxGo_spec _ _ _ h
      by_cases hj : j' = j
      · subst hj
        exact ⟨hr, fun κ hκ hin => hc κ (by omega) (by omega) hin⟩
      · exact ih _ _ hrest j' (by omega) (by omega)
    · rw [if_neg hr] at h; exact absurd h (by simp)

theorem closChunk_spec {ri lo hi : Nat} {data : List Nat} (h : closChunkOK ri lo hi data = true) :
    ri < 3 ∧ ∀ j, lo ≤ j → j < hi → repOK ri j = true ∧
      ∀ κ, κ < 64 → inFN (rhoOf ri + 85 * j) κ = true →
        ∃ rec, targetOK (repN ri j 0) (repN ri j 1) (repN ri j 2) (repN ri j 3) κ rec = true := by
  simp only [closChunkOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hlo⟩, hri⟩, h⟩ := h
  exact ⟨hri, fun j h1 h2 => closGo_spec _ _ _ h j h1 (by omega)⟩

/-! ### Base records -/

theorem bctxGo_succ (V0 V1 V2 V3 r : Nat) (cont : List Nat → Bool) (n κ : Nat) (data : List Nat) :
    bctxGo V0 V1 V2 V3 r cont (n + 1) κ data =
      (force κ fun κ =>
        if inFN r κ then
          match data with
          | [] => false
          | rec :: rest =>
            if baseRecOK V0 V1 V2 V3 κ rec then bctxGo V0 V1 V2 V3 r cont n (κ + 1) rest else false
        else bctxGo V0 V1 V2 V3 r cont n (κ + 1) data) := rfl

theorem bctxGo_spec {V0 V1 V2 V3 r : Nat} {cont : List Nat → Bool} :
    ∀ (n κ0 : Nat) (data : List Nat), bctxGo V0 V1 V2 V3 r cont n κ0 data = true →
    (∀ κ, κ0 ≤ κ → κ < κ0 + n → inFN r κ = true → ∃ rec, baseRecOK V0 V1 V2 V3 κ rec = true) ∧
      ∃ rest, cont rest = true := by
  intro n
  induction n with
  | zero => intro κ0 data h; exact ⟨fun κ h1 h2 => absurd h2 (by omega), data, h⟩
  | succ n ih =>
    intro κ0 data h
    rw [bctxGo_succ, force_eq] at h
    by_cases hin : inFN r κ0 = true
    · rw [if_pos hin] at h
      match data, h with
      | rec :: rest, h =>
        simp only at h
        by_cases ht : baseRecOK V0 V1 V2 V3 κ0 rec = true
        · rw [if_pos ht] at h
          obtain ⟨h1, h2⟩ := ih _ _ h
          refine ⟨fun κ hκ1 hκ2 hκ3 => ?_, h2⟩
          by_cases hk : κ = κ0
          · exact ⟨rec, hk ▸ ht⟩
          · exact h1 κ (by omega) (by omega) hκ3
        · rw [if_neg ht] at h; exact absurd h (by simp)
    · rw [if_neg hin] at h
      obtain ⟨h1, h2⟩ := ih _ _ h
      refine ⟨fun κ hκ1 hκ2 hκ3 => ?_, h2⟩
      by_cases hk : κ = κ0
      · subst hk; exact absurd hκ3 hin
      · exact h1 κ (by omega) (by omega) hκ3

theorem baseGo_succ (x y n u : Nat) (data : List Nat) :
    baseGo x y (n + 1) u data =
      (force u fun u =>
        if bvalid (x + 119) (y + 119) (u / 3 + 119) (u % 3) then
          force (u % 3 + 511 - (x + 119) - (y + 119) - (u / 3 + 119)) fun V3 =>
          force (clsN (x + 119) (y + 119) (u / 3 + 119) V3) fun r =>
          bctxGo (x + 119) (y + 119) (u / 3 + 119) V3 r (baseGo x y n (u + 1)) 64 0 data
        else baseGo x y n (u + 1) data) := rfl

theorem baseGo_spec {x y : Nat} : ∀ (n u : Nat) (data : List Nat), baseGo x y n u data = true →
    ∀ u', u ≤ u' → u' < u + n → bvalid (x + 119) (y + 119) (u' / 3 + 119) (u' % 3) = true →
      ∀ κ, κ < 64 →
        inFN (clsN (x + 119) (y + 119) (u' / 3 + 119) (u' % 3 + 511 - (x + 119) - (y + 119) - (u' / 3 + 119)))
          κ = true →
        ∃ rec, baseRecOK (x + 119) (y + 119) (u' / 3 + 119)
          (u' % 3 + 511 - (x + 119) - (y + 119) - (u' / 3 + 119)) κ rec = true := by
  intro n
  induction n with
  | zero => intro u data _ u' h1 h2; exact absurd h2 (by omega)
  | succ n ih =>
    intro u data h u' h1 h2 hv κ hκ hin
    rw [baseGo_succ, force_eq] at h
    by_cases hb : bvalid (x + 119) (y + 119) (u / 3 + 119) (u % 3) = true
    · rw [if_pos hb] at h
      simp only [force_eq] at h
      obtain ⟨hc, rest, hrest⟩ := bctxGo_spec _ _ _ h
      by_cases hu : u' = u
      · subst hu; exact hc κ (by omega) (by omega) hin
      · exact ih _ _ hrest u' (by omega) (by omega) hv κ hκ hin
    · rw [if_neg hb] at h
      by_cases hu : u' = u
      · subst hu; exact absurd hv hb
      · exact ih _ _ h u' (by omega) (by omega) hv κ hκ hin

theorem baseChunk_spec {x y : Nat} {data : List Nat} (h : baseChunkOK x y data = true) :
    x < 19 ∧ y < 19 ∧ ∀ u, u < 57 → bvalid (x + 119) (y + 119) (u / 3 + 119) (u % 3) = true →
      ∀ κ, κ < 64 →
        inFN (clsN (x + 119) (y + 119) (u / 3 + 119) (u % 3 + 511 - (x + 119) - (y + 119) - (u / 3 + 119)))
          κ = true →
        ∃ rec, baseRecOK (x + 119) (y + 119) (u / 3 + 119)
          (u % 3 + 511 - (x + 119) - (y + 119) - (u / 3 + 119)) κ rec = true := by
  simp only [baseChunkOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hy⟩, h⟩ := h
  exact ⟨hx, hy, fun u hu => baseGo_spec _ _ _ h u (by omega) (by omega)⟩

end KeranenAdditive.Kern
