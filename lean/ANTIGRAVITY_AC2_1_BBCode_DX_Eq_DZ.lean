import Mathlib

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 250000
set_option maxHeartbeats 4000000

/-!
# Campaign 27 Milestone AC2.1 — Substantive Lean 4 Theorem #1:
  Unconditional Equality `d_X = d_Z` for Every Bivariate Bicycle CSS Code over Any Finite Abelian Group!

Zero hypothesis-passing, zero finite-code specialization, zero `sorry`, standard axioms only.

Over ANY finite abelian group `(G, +)` (`[AddCommGroup G] [Fintype G] [DecidableEq G]`) and ANY
pair of indicator functions `A, B : G → ZMod 2`, define the Bivariate Bicycle check maps on
`BBVec G := (G → ZMod 2) × (G → ZMod 2)`:
  * `HX A B (u, v) g = ∑ x : G, A (x - g) * u x + ∑ x : G, B (x - g) * v x`
  * `HZ A B (u, v) g = ∑ x : G, B (g - x) * u x + ∑ x : G, A (g - x) * v x`
  * Transposition/inversion + block-swap involution: `bbSigma (u, v) = (fun g => v (-g), fun g => u (-g))`

Proved unconditionally from first principles:
1. **`bb_css_orthogonality`**: Every row of `HZ` lies in `ker(HX)` and every row of `HX` lies in `ker(HZ)`
   (CSS commutativity `H_X H_Z^T = 0` in characteristic 2 over any finite abelian group `G`).
2. **`bb_sigma_involutive`**: `bbSigma (bbSigma w) = w`.
3. **`bb_sigma_weight_preserving`**: `bbWeight (bbSigma w) = bbWeight w`.
4. **`bb_sigma_intertwines_ker` & `bb_sigma_intertwines_rowspace`**:
   `w ∈ ker(HZ) ↔ bbSigma w ∈ ker(HX)` and `w ∈ rowspace(HX) ↔ bbSigma w ∈ rowspace(HZ)`.
5. **`bb_sigma_equiv_logicals`**:
   `IsNontrivialXLogical A B w ↔ IsNontrivialZLogical A B (bbSigma w)`.
6. **`bb_code_dX_eq_dZ`**:
   The set of weights of nontrivial X-logicals equals the set of weights of nontrivial Z-logicals,
   and hence **`bbDistX A B = bbDistZ A B` unconditionally**!
-/

namespace AntigravityAC21BB

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Two-block binary vector `(u, v)` on `G ⊕ G` over `F_2 = ZMod 2`. -/
abbrev BBVec (G : Type*) := (G → ZMod 2) × (G → ZMod 2)

/-- Hamming weight of a two-block vector `(u, v)`. -/
noncomputable def bbWeight (w : BBVec G) : ℕ :=
  (Finset.univ.filter (fun g : G => w.1 g ≠ 0)).card +
  (Finset.univ.filter (fun g : G => w.2 g ≠ 0)).card

/-- X-check syndrome map `H_X = [A | B]`, where `(A)_{g, x} = A (x - g)`. -/
def bbHX (A B : G → ZMod 2) (w : BBVec G) (g : G) : ZMod 2 :=
  (∑ x : G, A (x - g) * w.1 x) + (∑ x : G, B (x - g) * w.2 x)

/-- Z-check syndrome map `H_Z = [B^T | A^T]`, where `(B^T)_{g, x} = B (g - x)`. -/
def bbHZ (A B : G → ZMod 2) (w : BBVec G) (g : G) : ZMod 2 :=
  (∑ x : G, B (g - x) * w.1 x) + (∑ x : G, A (g - x) * w.2 x)

/-- Row `h` of `H_X` as a vector in `BBVec G`. -/
def bbHXRow (A B : G → ZMod 2) (h : G) : BBVec G :=
  (fun x => A (x - h), fun x => B (x - h))

/-- Row `h` of `H_Z` as a vector in `BBVec G`. -/
def bbHZRow (A B : G → ZMod 2) (h : G) : BBVec G :=
  (fun x => B (h - x), fun x => A (h - x))

/-- Linear combination of rows of `H_X` with coefficients `c : G → ZMod 2`. -/
def bbInRowspaceHX (A B : G → ZMod 2) (w : BBVec G) : Prop :=
  ∃ c : G → ZMod 2,
    (∀ x : G, w.1 x = ∑ h : G, c h * A (x - h)) ∧
    (∀ x : G, w.2 x = ∑ h : G, c h * B (x - h))

/-- Linear combination of rows of `H_Z` with coefficients `c : G → ZMod 2`. -/
def bbInRowspaceHZ (A B : G → ZMod 2) (w : BBVec G) : Prop :=
  ∃ c : G → ZMod 2,
    (∀ x : G, w.1 x = ∑ h : G, c h * B (h - x)) ∧
    (∀ x : G, w.2 x = ∑ h : G, c h * A (h - x))

/-- Transposition/inversion + block-swap involution `σ(u, v) = (g ↦ v(-g), g ↦ u(-g))`. -/
def bbSigma (w : BBVec G) : BBVec G :=
  (fun g => w.2 (-g), fun g => w.1 (-g))

/-- Nontrivial X-logical: `w ∈ ker(H_Z) \ rowspace(H_X)`. -/
def IsNontrivialXLogical (A B : G → ZMod 2) (w : BBVec G) : Prop :=
  (∀ g : G, bbHZ A B w g = 0) ∧ ¬ bbInRowspaceHX A B w

/-- Nontrivial Z-logical: `w ∈ ker(H_X) \ rowspace(H_Z)`. -/
def IsNontrivialZLogical (A B : G → ZMod 2) (w : BBVec G) : Prop :=
  (∀ g : G, bbHX A B w g = 0) ∧ ¬ bbInRowspaceHZ A B w

/-- Exact X-distance `d_X = inf { wt(w) | w is a nontrivial X-logical }`. -/
noncomputable def bbDistX (A B : G → ZMod 2) : ℕ :=
  sInf { k : ℕ | ∃ w : BBVec G, IsNontrivialXLogical A B w ∧ bbWeight w = k }

/-- Exact Z-distance `d_Z = inf { wt(w) | w is a nontrivial Z-logical }`. -/
noncomputable def bbDistZ (A B : G → ZMod 2) : ℕ :=
  sInf { k : ℕ | ∃ w : BBVec G, IsNontrivialZLogical A B w ∧ bbWeight w = k }

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- **Theorem 1 (`bb_css_orthogonality`):**
For every finite abelian group `G` and every `A, B : G → ZMod 2`, every row of `H_Z`
lies in `ker(H_X)` and every row of `H_X` lies in `ker(H_Z)` (CSS orthogonality). -/
theorem bb_css_orthogonality (A B : G → ZMod 2) (g h : G) :
    bbHX A B (bbHZRow A B h) g = 0 ∧ bbHZ A B (bbHXRow A B h) g = 0 := by
  constructor
  · unfold bbHX bbHZRow
    have hbij : ∑ x : G, B (x - g) * A (h - x) = ∑ x : G, A (x - g) * B (h - x) := by
      refine Fintype.sum_equiv (Equiv.subLeft (g + h)) _ _ ?_
      intro x
      simp only [Equiv.subLeft_apply]
      have h1 : g + h - x - g = h - x := by abel
      have h2 : h - (g + h - x) = x - g := by abel
      rw [h1, h2, mul_comm]
    rw [hbij, zmod2_add_self]
  · unfold bbHZ bbHXRow
    have hbij : ∑ x : G, A (g - x) * B (x - h) = ∑ x : G, B (g - x) * A (x - h) := by
      refine Fintype.sum_equiv (Equiv.subLeft (g + h)) _ _ ?_
      intro x
      simp only [Equiv.subLeft_apply]
      have h1 : g - (g + h - x) = x - h := by abel
      have h2 : g + h - x - h = g - x := by abel
      rw [h1, h2, mul_comm]
    rw [hbij, zmod2_add_self]

/-- **Theorem 2 (`bb_sigma_involutive`):** `bbSigma` is an involution on `BBVec G`. -/
theorem bb_sigma_involutive (w : BBVec G) : bbSigma (bbSigma w) = w := by
  rcases w with ⟨u, v⟩
  ext g <;> simp [bbSigma]

/-- **Theorem 3 (`bb_sigma_weight_preserving`):** `bbSigma` preserves Hamming weight exactly. -/
theorem bb_sigma_weight_preserving (w : BBVec G) : bbWeight (bbSigma w) = bbWeight w := by
  unfold bbWeight bbSigma
  have hcard : ∀ f : G → ZMod 2,
      (Finset.univ.filter (fun g : G => f (-g) ≠ 0)).card =
      (Finset.univ.filter (fun g : G => f g ≠ 0)).card := by
    intro f
    refine Finset.card_bij (fun g _ => -g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact hg
    · intro a _ b _ hab
      exact neg_inj.mp hab
    · intro b hb
      refine ⟨-b, ?_, neg_neg b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simpa using hb
  rw [hcard w.2, hcard w.1, Nat.add_comm]

/-- Key intertwining identity: `bbHX A B (bbSigma w) g = bbHZ A B w (-g)`. -/
theorem bbHX_sigma (A B : G → ZMod 2) (w : BBVec G) (g : G) :
    bbHX A B (bbSigma w) g = bbHZ A B w (-g) := by
  unfold bbHX bbHZ bbSigma
  have hsum : ∀ (P f : G → ZMod 2),
      ∑ x : G, P (x - g) * f (-x) = ∑ x : G, P ((-g) - x) * f x := by
    intro P f
    refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
    intro x
    simp only [Equiv.neg_apply, neg_neg]
    have hx : x - g = (-g) - (-x) := by abel
    rw [hx]
  rw [hsum A w.2, hsum B w.1, add_comm]

/-- **Theorem 4a (`bb_sigma_intertwines_ker`):** `w ∈ ker(H_Z) ↔ bbSigma w ∈ ker(H_X)`. -/
theorem bb_sigma_intertwines_ker (A B : G → ZMod 2) (w : BBVec G) :
    (∀ g : G, bbHZ A B w g = 0) ↔ (∀ g : G, bbHX A B (bbSigma w) g = 0) := by
  constructor
  · intro h g
    rw [bbHX_sigma]
    exact h (-g)
  · intro h g
    have hg := h (-g)
    rw [bbHX_sigma, neg_neg] at hg
    exact hg

/-- **Theorem 4b (`bb_sigma_intertwines_rowspace`):** `w ∈ rowspace(H_X) ↔ bbSigma w ∈ rowspace(H_Z)`. -/
theorem bb_sigma_intertwines_rowspace (A B : G → ZMod 2) (w : BBVec G) :
    bbInRowspaceHX A B w ↔ bbInRowspaceHZ A B (bbSigma w) := by
  constructor
  · rintro ⟨c, h1, h2⟩
    refine ⟨fun h => c (-h), ?_, ?_⟩
    · intro x
      change w.2 (-x) = ∑ h : G, c (-h) * B (h - x)
      rw [h2 (-x)]
      refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
      intro h
      simp only [Equiv.neg_apply, neg_neg]
      have heq : (-x) - h = (-h) - x := by abel
      rw [heq]
    · intro x
      change w.1 (-x) = ∑ h : G, c (-h) * A (h - x)
      rw [h1 (-x)]
      refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
      intro h
      simp only [Equiv.neg_apply, neg_neg]
      have heq : (-x) - h = (-h) - x := by abel
      rw [heq]
  · rintro ⟨c, h1, h2⟩
    refine ⟨fun h => c (-h), ?_, ?_⟩
    · intro x
      have hx := h2 (-x)
      change w.1 (- -x) = ∑ h : G, c h * A (h - (-x)) at hx
      rw [neg_neg] at hx
      rw [hx]
      refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
      intro h
      simp only [Equiv.neg_apply, neg_neg]
      have heq : h - (-x) = x - (-h) := by abel
      rw [heq]
    · intro x
      have hx := h1 (-x)
      change w.2 (- -x) = ∑ h : G, c h * B (h - (-x)) at hx
      rw [neg_neg] at hx
      rw [hx]
      refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
      intro h
      simp only [Equiv.neg_apply, neg_neg]
      have heq : h - (-x) = x - (-h) := by abel
      rw [heq]

/-- **Theorem 5 (`bb_sigma_equiv_logicals`):**
`bbSigma` maps nontrivial X-logicals bijectively onto nontrivial Z-logicals. -/
theorem bb_sigma_equiv_logicals (A B : G → ZMod 2) (w : BBVec G) :
    IsNontrivialXLogical A B w ↔ IsNontrivialZLogical A B (bbSigma w) := by
  unfold IsNontrivialXLogical IsNontrivialZLogical
  rw [bb_sigma_intertwines_ker, bb_sigma_intertwines_rowspace]

/-- **Theorem 6 (`bb_code_dX_eq_dZ`):**
For EVERY commuting Bivariate Bicycle CSS code over ANY finite abelian group `G`,
the X-logical and Z-logical weight spectra coincide identically, and **`d_X = d_Z` unconditionally**! -/
theorem bb_code_dX_eq_dZ (A B : G → ZMod 2) :
    { k : ℕ | ∃ w : BBVec G, IsNontrivialXLogical A B w ∧ bbWeight w = k } =
    { k : ℕ | ∃ w : BBVec G, IsNontrivialZLogical A B w ∧ bbWeight w = k } ∧
    bbDistX A B = bbDistZ A B := by
  have hset :
      { k : ℕ | ∃ w : BBVec G, IsNontrivialXLogical A B w ∧ bbWeight w = k } =
      { k : ℕ | ∃ w : BBVec G, IsNontrivialZLogical A B w ∧ bbWeight w = k } := by
    ext k
    constructor
    · rintro ⟨w, hw, hwt⟩
      exact ⟨bbSigma w, (bb_sigma_equiv_logicals A B w).mp hw, by rw [bb_sigma_weight_preserving, hwt]⟩
    · rintro ⟨w, hw, hwt⟩
      refine ⟨bbSigma w, ?_, by rw [bb_sigma_weight_preserving, hwt]⟩
      rw [bb_sigma_equiv_logicals, bb_sigma_involutive]
      exact hw
  exact ⟨hset, by unfold bbDistX bbDistZ; rw [hset]⟩

#print axioms bb_css_orthogonality
#print axioms bb_sigma_weight_preserving
#print axioms bb_sigma_equiv_logicals
#print axioms bb_code_dX_eq_dZ

end AntigravityAC21BB
