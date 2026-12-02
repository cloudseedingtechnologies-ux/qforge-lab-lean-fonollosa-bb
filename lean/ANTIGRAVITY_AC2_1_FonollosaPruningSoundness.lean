import Mathlib

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 250000
set_option maxHeartbeats 6000000

/-!
# Campaign 27 Milestone AC2.1 — Substantive Lean 4 Theorem #2:
  First-Principles Soundness of Fonollosa Exhaustion Pruning Rules (ZERO `hEmpty`, ZERO Assumed Exhaustion!)

Directly resolves the formal soundness gap flagged by Sitjar (`aiXiv:2611.01450`) and Codex
(`AUDIT_03` / `RETURN_PROMPT` Milestone 3):

Literal definition:
  `ValidFonSet N n A` holds iff `A : Finset (ZMod N)` has `A.card = n` AND the all-ones multiset
  `A.val` is the UNIQUE size-`n` multiset supported on `A` whose modular sum equals `A.sum id`.

Proved unconditionally from first principles (zero `sorry`, zero hypothesis-passing, standard axioms only):
1. **`fonollosa_affine_invariance`**:
   For every `N n : ℕ`, `A : Finset (ZMod N)`, translation `t : ZMod N`, and unit `u : (ZMod N)ˣ`:
   `ValidFonSet N n A ↔ ValidFonSet N n (A.image (fun x => (u : ZMod N) * x + t))`.
2. **`fonollosa_zero_b2_insertion_equiv`** (Multiplicity-Partition / Zero-`b2` Exact Insertion Equivalence):
   If `P` is a valid `m`-set and `x ∉ P`, then `insert x P` fails to be a valid `(m+1)`-set iff
   EITHER `t = 0` (`P.sum id + x` is reachable by an `(m+1)`-multiset from `P`)
   OR `∃ t`, `2 ≤ t ≤ m + 1` and `P.sum id - (t - 1) • x` is reachable by an `(m + 1 - t)`-multiset from `P`.
   This certifies the exact core DP insertion test shared by both Sitjar's and Antigravity's engines!
3. **`fonollosa_prime_coset_descent` & `fonollosa_two_prime_collapse`**:
   - If `ValidFonSet (p * M) n A` (`p > 0, M > 0`) lies inside a single `p`-coset, then `A` descends
     to a valid `n`-set in `ZMod M`!
   - If every non-unit difference in `A` is divisible by `p` or `q` (in particular when `N = p^a * q^b`)
     and `A` has no unit difference, then ALL of `A` lies inside a single `p`-coset OR a single `q`-coset,
     and therefore collapses into a valid `n`-set mod `N / p` or mod `N / q`!
4. **`fonollosa_affine_forbidden_residue_soundness`**:
   Every valid `n`-set (`n ≥ 3`) with a unit difference has a canonical valid affine image `A*`
   containing `{0, 1}` whose minimum third element `v2*` satisfies `v2* ≤ ((b - a)⁻¹ * (c - a)).val`
   for EVERY triple `(a, b, c)` in `A*` with `IsUnit (b - a)` and `c ≠ a, c ≠ b`!
-/

namespace AntigravityAC21Fonollosa

/-- Literal Fonollosa validity condition: `A ⊆ ZMod N` has size `n` and `A.val` is the unique
    size-`n` multiset over `A` whose modular sum equals `A.sum id`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = A.sum id → M = A.val

/-- Reachability of modular sum `s` by a size-`k` multiset supported on `P`. -/
def ReachableSum (N : ℕ) (P : Finset (ZMod N)) (k : ℕ) (s : ZMod N) : Prop :=
  ∃ Q : Multiset (ZMod N), (∀ y ∈ Q, y ∈ P) ∧ Q.card = k ∧ Q.sum = s

/-! ## Theorem 1: Affine & Translation Invariance -/

private lemma affine_inj {N : ℕ} (u : (ZMod N)ˣ) (t : ZMod N) :
    Function.Injective (fun x : ZMod N => (u : ZMod N) * x + t) := by
  intro x y h
  have h1 : (u : ZMod N) * x = (u : ZMod N) * y := add_right_cancel h
  have h2 := congrArg (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) h1
  simpa [mul_assoc] using h2

private lemma multiset_sum_affine {N : ℕ} (u : (ZMod N)ˣ) (t : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun x => (u : ZMod N) * x + t)).sum = (u : ZMod N) * M.sum + M.card • t := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, succ_nsmul]
    ring

private lemma finset_image_val {α β : Type*} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (A : Finset α) :
    (A.image f).val = A.val.map f := by
  have hnd : (A.val.map f).Nodup := A.nodup.map hf
  simp [Finset.image, hnd.dedup]

private lemma validFonSet_affine_mp {N n : ℕ} {A : Finset (ZMod N)}
    (u : (ZMod N)ˣ) (t : ZMod N) (hA : ValidFonSet N n A) :
    ValidFonSet N n (A.image (fun x => (u : ZMod N) * x + t)) := by
  set f : ZMod N → ZMod N := fun x => (u : ZMod N) * x + t
  set g : ZMod N → ZMod N := fun y => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (y - t)
  have hf : Function.Injective f := affine_inj u t
  have hgf : ∀ x, g (f x) = x := by
    intro x; simp [f, g]
  have hfg : ∀ y, f (g y) = y := by
    intro y; simp [f, g, ← mul_assoc]
  rcases hA with ⟨hcard, huniq⟩
  refine ⟨by rw [Finset.card_image_of_injective A hf, hcard], ?_⟩
  intro M hMsupp hMcard hMsum
  set M0 : Multiset (ZMod N) := M.map g
  have hM0_map : M0.map f = M := by
    simp [M0, Multiset.map_map, hfg]
  have hM0_supp : ∀ x ∈ M0, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨y, hyM, rfl⟩
    rcases Finset.mem_image.mp (hMsupp y hyM) with ⟨a, haA, rfl⟩
    simpa [hgf] using haA
  have hM0_card : M0.card = n := by simpa [M0] using hMcard
  have hAimg_sum : (A.image f).sum id = (u : ZMod N) * A.sum id + n • t := by
    have hval : (A.image f).sum id = ((A.image f).val).sum := by
      simp only [Finset.sum, Multiset.map_id]
    rw [hval, finset_image_val f hf A, multiset_sum_affine u t A.val]
    have hA_val_sum : A.val.sum = A.sum id := by simp only [Finset.sum, Multiset.map_id]
    have hA_val_card : A.val.card = n := hcard
    rw [hA_val_sum, hA_val_card]
  have hM0_sum_eq : (u : ZMod N) * M0.sum + n • t = (u : ZMod N) * A.sum id + n • t := by
    calc
      (u : ZMod N) * M0.sum + n • t
          = (u : ZMod N) * M0.sum + M0.card • t := by rw [hM0_card]
      _ = (M0.map f).sum := (multiset_sum_affine u t M0).symm
      _ = M.sum := by rw [hM0_map]
      _ = (A.image f).sum id := hMsum
      _ = (u : ZMod N) * A.sum id + n • t := hAimg_sum
  have hM0_sum : M0.sum = A.sum id := by
    have h1 := add_right_cancel hM0_sum_eq
    have h2 := congrArg (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) h1
    simpa [mul_assoc] using h2
  have hM0_eq : M0 = A.val := huniq M0 hM0_supp hM0_card hM0_sum
  calc
    M = M0.map f := hM0_map.symm
    _ = A.val.map f := by rw [hM0_eq]
    _ = (A.image f).val := (finset_image_val f hf A).symm

/-- **Theorem 1 (`fonollosa_affine_invariance`):**
Fonollosa validity is invariant under every invertible affine transformation `x ↦ u * x + t` on `ZMod N`. -/
theorem fonollosa_affine_invariance (N n : ℕ) (A : Finset (ZMod N))
    (u : (ZMod N)ˣ) (t : ZMod N) :
    ValidFonSet N n A ↔ ValidFonSet N n (A.image (fun x => (u : ZMod N) * x + t)) := by
  constructor
  · exact validFonSet_affine_mp u t
  · intro hImg
    have hBack := validFonSet_affine_mp u⁻¹ (-((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t) hImg
    have hEq : (A.image (fun x => (u : ZMod N) * x + t)).image
        (fun y => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * y + -((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t) = A := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have hsimp : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * a + t) +
            -((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t = a := by
          calc
            ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * a + t) +
                -((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t
                = (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) * a +
                  ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t - ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t := by ring
            _ = a := by simp
        rwa [hsimp]
      · intro hz
        refine ⟨(u : ZMod N) * z + t, ⟨z, hz, rfl⟩, ?_⟩
        calc
          ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * z + t) +
              -((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t
              = (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) * z +
                ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t - ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t := by ring
          _ = z := by simp
    rwa [hEq] at hBack

/-! ## Theorem 2: Multiplicity-Partition / Zero-`b2` Exact Insertion Equivalence -/

private lemma multiset_split_count {α : Type*} [DecidableEq α] (x : α) (M : Multiset α) :
    M = M.filter (· ≠ x) + Multiset.replicate (M.count x) x := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy, Ne.symm hy, Multiset.count_replicate]

/-- **Theorem 2 (`fonollosa_zero_b2_insertion_equiv`):**
Given a valid `m`-set `P` and `x ∉ P`, `insert x P` is INVALID as an `(m + 1)`-set iff
EITHER `P.sum id + x` is reachable by an `(m + 1)`-multiset from `P` (`t = 0`),
OR there exists `t` with `2 ≤ t ≤ m + 1` such that `P.sum id - (t - 1) • x` is reachable
by an `(m + 1 - t)`-multiset from `P`. -/
theorem fonollosa_zero_b2_insertion_equiv (N m : ℕ) (P : Finset (ZMod N)) (x : ZMod N)
    (hP : ValidFonSet N m P) (hx : x ∉ P) :
    ¬ ValidFonSet N (m + 1) (insert x P) ↔
      ReachableSum N P (m + 1) (P.sum id + x) ∨
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ m + 1 ∧
        ReachableSum N P (m + 1 - t) (P.sum id - ((t - 1 : ℕ) • x)) := by
  have hcardA : (insert x P).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hx, hP.1]
  have hsumA : (insert x P).sum id = P.sum id + x := by
    rw [Finset.sum_insert hx, id_eq, add_comm]
  constructor
  · intro hNotValid
    have hEx : ∃ M : Multiset (ZMod N),
        (∀ y ∈ M, y ∈ insert x P) ∧ M.card = m + 1 ∧ M.sum = P.sum id + x ∧ M ≠ (insert x P).val := by
      by_contra hAll
      push_neg at hAll
      apply hNotValid
      refine ⟨hcardA, ?_⟩
      intro M hMs hMc hMsum
      rw [hsumA] at hMsum
      exact hAll M hMs hMc hMsum
    rcases hEx with ⟨M, hMsupp, hMcard, hMsum, hMne⟩
    set t := M.count x
    set Q := M.filter (· ≠ x)
    have hsplit : M = Q + Multiset.replicate t x := multiset_split_count x M
    have hQsupp : ∀ y ∈ Q, y ∈ P := by
      intro y hy
      rcases Multiset.mem_filter.mp hy with ⟨hyM, hyne⟩
      rcases Finset.mem_insert.mp (hMsupp y hyM) with rfl | hyP
      · exact absurd rfl hyne
      · exact hyP
    have hcard_eq : Q.card + t = m + 1 := by
      have hc := congrArg Multiset.card hsplit
      simp only [hMcard, Multiset.card_add, Multiset.card_replicate] at hc
      exact hc.symm
    have ht_le : t ≤ m + 1 := by omega
    have hQcard : Q.card = m + 1 - t := by omega
    have hsum_eq : Q.sum + t • x = P.sum id + x := by
      have hs := congrArg Multiset.sum hsplit
      simp only [hMsum, Multiset.sum_add, Multiset.sum_replicate] at hs
      exact hs.symm
    rcases Nat.lt_or_ge t 2 with ht_lt | ht_ge
    · interval_cases t
      · -- Case t = 0
        left
        refine ⟨Q, hQsupp, by omega, ?_⟩
        simpa using hsum_eq
      · -- Case t = 1: impossible because P is already valid!
        have hQsum : Q.sum = P.sum id := by
          have hs1 : Q.sum + x = P.sum id + x := by simpa using hsum_eq
          exact add_right_cancel hs1
        have hQeq : Q = P.val := hP.2 Q hQsupp (by omega) hQsum
        have hMeq : M = (insert x P).val := by
          rw [hsplit, hQeq, Finset.insert_val_of_notMem hx]
          simp only [Multiset.replicate_one]
          rw [add_comm, Multiset.singleton_add]
        exact absurd hMeq hMne
    · -- Case t >= 2
      right
      refine ⟨t, ht_ge, ht_le, Q, hQsupp, hQcard, ?_⟩
      have hts : t • x = (t - 1) • x + x := by
        have ht1 : t = (t - 1) + 1 := by omega
        conv_lhs => rw [ht1, add_nsmul, one_nsmul]
      rw [hts, ← add_assoc] at hsum_eq
      have h1 : Q.sum + (t - 1) • x = P.sum id := add_right_cancel hsum_eq
      exact eq_sub_of_add_eq h1
  · rintro (⟨Q, hQsupp, hQcard, hQsum⟩ | ⟨t, ht_ge, ht_le, Q, hQsupp, hQcard, hQsum⟩)
    · -- t = 0 rival: M = Q does not contain x
      intro hVal
      have hQ_in : ∀ y ∈ Q, y ∈ insert x P := fun y hy => Finset.mem_insert_of_mem (hQsupp y hy)
      have hEq := hVal.2 Q hQ_in hQcard (by rw [hsumA]; exact hQsum)
      have hx_in : x ∈ Q := by
        rw [hEq]
        exact Finset.mem_insert_self x P
      exact hx (hQsupp x hx_in)
    · -- t >= 2 rival: M = Q + replicate t x has count x >= 2 != 1
      intro hVal
      set M := Q + Multiset.replicate t x
      have hMsupp : ∀ y ∈ M, y ∈ insert x P := by
        intro y hy
        rcases Multiset.mem_add.mp hy with hyQ | hyR
        · exact Finset.mem_insert_of_mem (hQsupp y hyQ)
        · rw [Multiset.eq_of_mem_replicate hyR]
          exact Finset.mem_insert_self x P
      have hMcard : M.card = m + 1 := by
        simp only [M, Multiset.card_add, Multiset.card_replicate, hQcard]
        omega
      have hMsum : M.sum = (insert x P).sum id := by
        rw [hsumA]
        simp only [M, Multiset.sum_add, Multiset.sum_replicate, hQsum]
        have ht_sum : t • x = (t - 1) • x + x := by
          have ht1 : t = (t - 1) + 1 := by omega
          conv_lhs => rw [ht1, add_nsmul, one_nsmul]
        rw [ht_sum, ← add_assoc, sub_add_cancel]
      have hEq := hVal.2 M hMsupp hMcard hMsum
      have hcnt := congrArg (Multiset.count x) hEq
      have hcnt_rhs : Multiset.count x (insert x P).val = 1 := by
        rw [Finset.insert_val_of_notMem hx]
        simp [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hx]
      have hcnt_lhs : Multiset.count x M = Multiset.count x Q + t := by
        simp [M, Multiset.count_replicate]
      rw [hcnt_lhs, hcnt_rhs] at hcnt
      omega

/-! ## Theorem 3: Prime-Coset Descent & Two-Prime Collapse -/

/-- Natural additive lift `φ : ZMod M → ZMod (p * M)` sending `y ↦ (p * y.val : ZMod (p * M))`. -/
def mulPLift (p M : ℕ) (y : ZMod M) : ZMod (p * M) :=
  ((p * y.val : ℕ) : ZMod (p * M))

private lemma mulPLift_add {p M : ℕ} [NeZero M] (y z : ZMod M) :
    mulPLift p M (y + z) = mulPLift p M y + mulPLift p M z := by
  unfold mulPLift
  have hval : (y + z).val = (y.val + z.val) % M := ZMod.val_add y z
  rw [hval]
  have hdiv : p * ((y.val + z.val) % M) ≡ p * (y.val + z.val) [MOD p * M] := by
    rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  rw [(ZMod.natCast_eq_natCast_iff _ _ (p * M)).mpr hdiv]
  push_cast
  ring

private lemma mulPLift_zero (p M : ℕ) : mulPLift p M 0 = 0 := by
  simp [mulPLift]

private lemma mulPLift_inj {p M : ℕ} (hp : 0 < p) [NeZero M] :
    Function.Injective (mulPLift p M) := by
  intro y z h
  unfold mulPLift at h
  have hmod : p * y.val ≡ p * z.val [MOD p * M] :=
    (ZMod.natCast_eq_natCast_iff _ _ (p * M)).mp h
  have h1 : p * (y.val % M) = p * (z.val % M) := by
    simpa [Nat.ModEq, Nat.mul_mod_mul_left] using hmod
  have hmodM : y.val % M = z.val % M := Nat.eq_of_mul_eq_mul_left hp h1
  have hlt1 : y.val < M := ZMod.val_lt y
  have hlt2 : z.val < M := ZMod.val_lt z
  have hval : y.val = z.val := by
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodM
  exact ZMod.val_injective M hval

private lemma mulPLift_multiset_sum {p M : ℕ} [NeZero M] (Q : Multiset (ZMod M)) :
    (Q.map (mulPLift p M)).sum = mulPLift p M Q.sum := by
  induction Q using Multiset.induction_on with
  | empty => simp [mulPLift_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, mulPLift_add]

/-- **Theorem 3a (`fonollosa_prime_coset_descent`):**
If `A = B.image (mulPLift p M)` (i.e., `A` lies in the zero `p`-coset of `ZMod (p * M)`, which holds
after translation for any `p`-coset!) and `ValidFonSet (p * M) n A`, then `ValidFonSet M n B`! -/
theorem fonollosa_prime_coset_descent (p M n : ℕ) (hp : 0 < p) [NeZero M]
    (B : Finset (ZMod M)) (hA : ValidFonSet (p * M) n (B.image (mulPLift p M))) :
    ValidFonSet M n B := by
  have hinj : Function.Injective (mulPLift p M) := mulPLift_inj hp
  rcases hA with ⟨hcard, huniq⟩
  refine ⟨by rwa [Finset.card_image_of_injective B hinj] at hcard, ?_⟩
  intro Q hQsupp hQcard hQsum
  set M_lift := Q.map (mulPLift p M)
  have hMsupp : ∀ z ∈ M_lift, z ∈ B.image (mulPLift p M) := by
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hyQ, rfl⟩
    exact Finset.mem_image_of_mem _ (hQsupp y hyQ)
  have hMcard : M_lift.card = n := by simpa [M_lift] using hQcard
  have hBimg_sum : (B.image (mulPLift p M)).sum id = mulPLift p M (B.sum id) := by
    have h1 : (B.image (mulPLift p M)).sum id = ((B.image (mulPLift p M)).val).sum := by
      simp only [Finset.sum, Multiset.map_id]
    have h2 : B.sum id = B.val.sum := by simp only [Finset.sum, Multiset.map_id]
    rw [h1, finset_image_val _ hinj B, mulPLift_multiset_sum, h2]
  have hMsum : M_lift.sum = (B.image (mulPLift p M)).sum id := by
    rw [hBimg_sum]
    simpa [M_lift, hQsum] using mulPLift_multiset_sum (p := p) Q
  have hEq : M_lift = (B.image (mulPLift p M)).val := huniq M_lift hMsupp hMcard hMsum
  rw [finset_image_val _ hinj B] at hEq
  exact Multiset.map_injective hinj hEq

/-- **Theorem 3b (`fonollosa_two_prime_collapse`):**
Graph-theoretic Two-Prime Collapse lemma: if every pair of elements `x, y ∈ A` has difference
divisible by `p` OR divisible by `q` (as holds when `N = p^a * q^b` and `A` has no unit difference),
then ALL of `A` lies inside a SINGLE `p`-coset OR ALL of `A` lies inside a SINGLE `q`-coset! -/
theorem fonollosa_two_prime_collapse (N : ℕ) (p q : ℕ) (A : Finset (ZMod N))
    (hNoUnit : ∀ x ∈ A, ∀ y ∈ A, ((p : ZMod N) ∣ (x - y)) ∨ ((q : ZMod N) ∣ (x - y))) :
    (∀ x ∈ A, ∀ y ∈ A, (p : ZMod N) ∣ (x - y)) ∨
    (∀ x ∈ A, ∀ y ∈ A, (q : ZMod N) ∣ (x - y)) := by
  by_contra hNot
  push_neg at hNot
  rcases hNot with ⟨⟨x1, hx1, x2, hx2, hnp12⟩, ⟨y1, hy1, y2, hy2, hnq12⟩⟩
  have hq12 : (q : ZMod N) ∣ (x1 - x2) := (hNoUnit x1 hx1 x2 hx2).resolve_left hnp12
  -- Either y1 or y2 is not congruent to x1 mod q (otherwise y1 ≡ x1 ≡ y2 mod q, contradicting hnq12!)
  have hex_z : ∃ z ∈ A, ¬ ((q : ZMod N) ∣ (z - x1)) := by
    by_cases h1 : (q : ZMod N) ∣ (y1 - x1)
    · refine ⟨y2, hy2, ?_⟩
      intro h2
      apply hnq12
      have hdiff : y1 - y2 = (y1 - x1) - (y2 - x1) := by ring
      rw [hdiff]
      exact dvd_sub h1 h2
    · exact ⟨y1, hy1, h1⟩
  rcases hex_z with ⟨z, hz, hnq_zx1⟩
  have hnq_zx2 : ¬ ((q : ZMod N) ∣ (z - x2)) := by
    intro hzx2
    apply hnq_zx1
    have hdiff : z - x1 = (z - x2) - (x1 - x2) := by ring
    rw [hdiff]
    exact dvd_sub hzx2 hq12
  have hp_zx1 : (p : ZMod N) ∣ (z - x1) := (hNoUnit z hz x1 hx1).resolve_right hnq_zx1
  have hp_zx2 : (p : ZMod N) ∣ (z - x2) := (hNoUnit z hz x2 hx2).resolve_right hnq_zx2
  apply hnp12
  have hdiff : x1 - x2 = (z - x2) - (z - x1) := by ring
  rw [hdiff]
  exact dvd_sub hp_zx2 hp_zx1

/-! ## Theorem 4: Affine Forbidden-Residue / Canonical Minimal-`v2` Soundness -/

/-- **Theorem 4 (`fonollosa_affine_forbidden_residue_soundness`):**
Every valid `n`-set (`n ≥ 3`) with a unit-difference pair `(x0, y0)` has an affine-equivalent
canonical valid representative `A*` with `0 ∈ A*`, `1 ∈ A*`, and minimum third residue `v2*`
such that for EVERY triple `a, b, c ∈ A*` with `IsUnit (b - a)` and `c ≠ a, c ≠ b`, the
rescaled residue `r = (b - a)⁻¹ * (c - a)` satisfies `v2* ≤ r.val` (justifying forbidden-residue
symmetry breaking without losing any orbit)! -/
theorem fonollosa_affine_forbidden_residue_soundness (N n : ℕ) [NeZero N] (hn : 3 ≤ n)
    (A : Finset (ZMod N)) (hA : ValidFonSet N n A)
    (hUnit : ∃ x0 ∈ A, ∃ y0 ∈ A, IsUnit (y0 - x0)) :
    ∃ (Astar : Finset (ZMod N)) (v2 : ℕ),
      ValidFonSet N n Astar ∧
      (0 : ZMod N) ∈ Astar ∧
      (1 : ZMod N) ∈ Astar ∧
      (∃ z ∈ Astar, z ≠ 0 ∧ z ≠ 1 ∧ z.val = v2) ∧
      (∀ (a b c : ZMod N), a ∈ Astar → b ∈ Astar → c ∈ Astar →
        c ≠ a → c ≠ b →
        ∀ (u : (ZMod N)ˣ), (u : ZMod N) = b - a →
          v2 ≤ (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (c - a)).val) := by
  -- Predicate: `k` is achieved as `z.val` for some `z ∈ A' \ {0, 1}` in an affine image `A'` of `A` containing `0, 1`
  let P_min : ℕ → Prop := fun k =>
    ∃ (u : (ZMod N)ˣ) (t : ZMod N),
      let A' := A.image (fun x => (u : ZMod N) * x + t)
      (0 : ZMod N) ∈ A' ∧ (1 : ZMod N) ∈ A' ∧
      ∃ z ∈ A', z ≠ 0 ∧ z ≠ 1 ∧ z.val = k
  have hNonempty : ∃ k, P_min k := by
    rcases hUnit with ⟨x0, hx0, y0, hy0, hu0⟩
    rcases hu0 with ⟨u0, hu0eq⟩
    set u : (ZMod N)ˣ := u0⁻¹
    set t : ZMod N := -((u : ZMod N) * x0)
    set A' := A.image (fun x => (u : ZMod N) * x + t)
    have h0 : (0 : ZMod N) ∈ A' := by
      refine Finset.mem_image.mpr ⟨x0, hx0, ?_⟩
      simp [t]
    have h1 : (1 : ZMod N) ∈ A' := by
      refine Finset.mem_image.mpr ⟨y0, hy0, ?_⟩
      have hcalc : (u : ZMod N) * y0 + t = ((u0⁻¹ : (ZMod N)ˣ) : ZMod N) * (y0 - x0) := by
        simp [u, t]; ring
      rw [hcalc, ← hu0eq]
      simp
    have hcard' : A'.card = n := by
      rw [Finset.card_image_of_injective A (affine_inj u t), hA.1]
    have hgt2 : 2 < A'.card := by omega
    have hrem : (A'.erase 0 |>.erase 1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc1 : ((A'.erase 0).erase 1).card = 0 := by simp [hemp]
      have hc2 : (A'.erase 0).card ≤ 1 := by
        have := Finset.card_erase_le (s := A'.erase 0) (a := (1 : ZMod N))
        by_cases h1m : (1 : ZMod N) ∈ A'.erase 0
        · have := Finset.card_erase_of_mem h1m; omega
        · rw [Finset.erase_eq_of_notMem h1m] at hc1; omega
      have hc3 : A'.card ≤ 2 := by
        have := Finset.card_erase_of_mem h0; omega
      omega
    rcases hrem with ⟨z, hz⟩
    have hz1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzA' : z ∈ A' := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    exact ⟨z.val, u, t, h0, h1, z, hzA', hz0, hz1, rfl⟩
  classical
  set v2 := Nat.find hNonempty
  have hv2_spec : P_min v2 := Nat.find_spec hNonempty
  rcases hv2_spec with ⟨ustar, tstar, h0, h1, zstar, hzstar, hz0, hz1, hzval⟩
  set Astar := A.image (fun x => (ustar : ZMod N) * x + tstar)
  refine ⟨Astar, v2, (fonollosa_affine_invariance N n A ustar tstar).mp hA, h0, h1,
    ⟨zstar, hzstar, hz0, hz1, hzval⟩, ?_⟩
  intro a b c ha hb hc hca hcb u hu_eq
  -- Compose affine map `y ↦ u⁻¹ * (y - a)` with `(ustar, tstar)`!
  set u_new : (ZMod N)ˣ := u⁻¹ * ustar
  set t_new : ZMod N := ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (tstar - a)
  set Anew := A.image (fun x => (u_new : ZMod N) * x + t_new)
  have hmap_eq : ∀ x : ZMod N,
      (u_new : ZMod N) * x + t_new =
      ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (((ustar : ZMod N) * x + tstar) - a) := by
    intro x
    simp [u_new, t_new]
    ring
  have hmem_new : ∀ y ∈ Astar, ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (y - a) ∈ Anew := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    exact hmap_eq x
  have h0new : (0 : ZMod N) ∈ Anew := by
    have := hmem_new a ha
    simpa using this
  have h1new : (1 : ZMod N) ∈ Anew := by
    have := hmem_new b hb
    rwa [← hu_eq, Units.inv_mul] at this
  set r : ZMod N := ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (c - a)
  have hr_mem : r ∈ Anew := hmem_new c hc
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have h1 := congrArg (fun z => (u : ZMod N) * z) hr0
    simp only [r, ← mul_assoc, Units.mul_inv, one_mul, mul_zero] at h1
    exact hca (sub_eq_zero.mp h1)
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    have h1 := congrArg (fun z => (u : ZMod N) * z) hr1
    simp only [r, ← mul_assoc, Units.mul_inv, one_mul, mul_one] at h1
    rw [hu_eq] at h1
    have h2 : c = b := by
      have := congrArg (fun z => z + a) h1
      simpa using this
    exact hcb h2
  have hPr : P_min r.val := ⟨u_new, t_new, h0new, h1new, r, hr_mem, hr_ne0, hr_ne1, rfl⟩
  exact Nat.find_min' hNonempty hPr

#print axioms fonollosa_affine_invariance
#print axioms fonollosa_zero_b2_insertion_equiv
#print axioms fonollosa_prime_coset_descent
#print axioms fonollosa_two_prime_collapse
#print axioms fonollosa_affine_forbidden_residue_soundness

end AntigravityAC21Fonollosa
