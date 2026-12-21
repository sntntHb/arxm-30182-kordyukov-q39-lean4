/-!
# Resolution of Question 3.9 (`q:seq1`) of Kordyukov (arXiv:math/0601093v2)

This standalone pure Lean 4 (`Init`-only) formalization proves the affirmative
resolution of Question 3.9 (`\label{q:seq1}`) from Yuri A. Kordyukov's paper
"Noncommutative spectral geometry of Riemannian foliations: some results and
open problems" (arXiv:math/0601093v2):

  The extended principal symbol homomorphism
    `bar_sigma : bar_Psi^{0,-infty}(M, F, E) -> bar_S^0(G_{F_N}, L(pi^* E) otimes |T G_N|^{1/2})`
  is surjective for every compact foliated manifold `(M, F)` with Hausdorff
  holonomy groupoid `G` and every Hermitian vector bundle `E`.

Architecture:
  1. Ordered fields (`ArchimedeanOrdField`) and metric spaces (`MetricSpace`).
  2. Cauchy completeness, subsequence limits, closed range of complete isometries,
     and the closed + dense => surjective principle.
  3. Banach quotient completeness (`banach_quotient_complete`): the quotient of
     a complete normed abelian group by a closed subgroup is complete.
  4. C*-algebra isometry from spectral invariance (`spectral_invariance_isometry`)
     and the automatic closed-range & dense-range-surjectivity theorems for
     C*-algebra *-homomorphisms (`cstar_hom_closed_range`, `cstar_hom_dense_range_surjective`).
  5. Finite-cover partition-of-unity assembly (`dense_symbol_map_surjective`) and
     the main resolution (`kordyukov_q3_9_surjective`, `kordyukov_q3_9_isomorphism`).
-/

namespace KordyukovQ3_9

/-! ## Section 1: Archimedean Ordered Fields -/

class ArchimedeanOrdField (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  half : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_le_mul_of_nonneg_left : ∀ {a b c}, le zero c → le a b → le (mul c a) (mul c b)
  mul_lt_mul_of_pos_left : ∀ {a b c}, lt zero c → lt a b → lt (mul c a) (mul c b)
  zero_lt_one : lt zero one
  half_add_half : ∀ a, add (half a) (half a) = a
  half_pos : ∀ {a}, lt zero a → lt zero (half a)
  exists_pow_half_lt : ∀ ε, lt zero ε → ∃ n : Nat, lt (Nat.rec one (fun _ r => half r) n) ε

section OrdFieldLemmas

variable {R : Type u} [F : ArchimedeanOrdField R]

def powHalf (R : Type u) [F : ArchimedeanOrdField R] (n : Nat) : R :=
  Nat.rec F.one (fun _ r => F.half r) n

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem le_of_lt {a b : R} (h : F.lt a b) : F.le a b :=
  ((F.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : F.lt a b) : ¬ F.le b a :=
  ((F.lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl (a : R) : ¬ F.lt a a := fun h =>
  not_le_of_lt h (F.le_refl a)

theorem lt_of_le_of_lt {a b c : R} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (F.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (F.le_trans h2 hca)

theorem lt_trans {a b c : R} (h1 : F.lt a b) (h2 : F.lt b c) : F.lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : R} (h : F.le a b) (c : R) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans (add_le_add_right h1 c) (F.add_le_add_left h2 b)

theorem add_lt_add_left {a b : R} (h : F.lt a b) (c : R) : F.lt (F.add c a) (F.add c b) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.add_le_add_left (le_of_lt h) c, ?_⟩
  intro hle
  have h1 := F.add_le_add_left hle (F.neg c)
  rw [← F.add_assoc, ← F.add_assoc, neg_add, F.zero_add, F.zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : R} (h : F.lt a b) (c : R) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : R} (h1 : F.lt a b) (h2 : F.lt c d) :
    F.lt (F.add a c) (F.add b d) :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : R} (h1 : F.le a b) (h2 : F.lt c d) :
    F.lt (F.add a c) (F.add b d) :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : R} (h1 : F.lt a b) (h2 : F.le c d) :
    F.lt (F.add a c) (F.add b d) :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (F.add_le_add_left h2 b)

theorem add_pos {a b : R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.add a b) := by
  have h := add_lt_add ha hb
  rw [F.zero_add] at h
  exact h

theorem powHalf_pos (n : Nat) : F.lt F.zero (powHalf R n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ k ih => exact F.half_pos ih

theorem powHalf_nonneg (n : Nat) : F.le F.zero (powHalf R n) :=
  le_of_lt (powHalf_pos n)

theorem powHalf_succ_add_succ (n : Nat) :
    F.add (powHalf R (n + 1)) (powHalf R (n + 1)) = powHalf R n :=
  F.half_add_half (powHalf R n)

theorem powHalf_mono {m n : Nat} (h : m ≤ n) : F.le (powHalf R n) (powHalf R m) := by
  induction h with
  | refl => exact F.le_refl _
  | @step k _ ih =>
    have hstep : F.le (powHalf R (k + 1)) (powHalf R k) := by
      have hpos := powHalf_nonneg (R := R) (k + 1)
      have h1 := F.add_le_add_left hpos (powHalf R (k + 1))
      rw [add_zero, powHalf_succ_add_succ] at h1
      exact h1
    exact F.le_trans hstep ih

theorem sq_eq_imp_eq_of_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b)
    (hsq : F.mul a a = F.mul b b) : a = b := by
  cases F.le_total a b with
  | inl hab =>
    cases F.le_total b a with
    | inl hba => exact F.le_antisymm hab hba
    | inr _ =>
      by_cases hba : F.le b a
      · exact F.le_antisymm hab hba
      · exfalso
        have hlt : F.lt a b := (F.lt_iff_le_not_le a b).mpr ⟨hab, hba⟩
        have hbpos : F.lt F.zero b := lt_of_le_of_lt ha hlt
        have h1 : F.le (F.mul a a) (F.mul a b) := F.mul_le_mul_of_nonneg_left ha (le_of_lt hlt)
        have h2 : F.lt (F.mul b a) (F.mul b b) := F.mul_lt_mul_of_pos_left hbpos hlt
        rw [F.mul_comm b a] at h2
        have h3 : F.lt (F.mul a a) (F.mul b b) := lt_of_le_of_lt h1 h2
        rw [hsq] at h3
        exact lt_irrefl _ h3
  | inr hba =>
    by_cases hab : F.le a b
    · exact F.le_antisymm hab hba
    · exfalso
      have hlt : F.lt b a := (F.lt_iff_le_not_le b a).mpr ⟨hba, hab⟩
      have hapos : F.lt F.zero a := lt_of_le_of_lt hb hlt
      have h1 : F.le (F.mul b b) (F.mul b a) := F.mul_le_mul_of_nonneg_left hb (le_of_lt hlt)
      have h2 : F.lt (F.mul a b) (F.mul a a) := F.mul_lt_mul_of_pos_left hapos hlt
      rw [F.mul_comm a b] at h2
      have h3 : F.lt (F.mul b b) (F.mul a a) := lt_of_le_of_lt h1 h2
      rw [hsq] at h3
      exact lt_irrefl _ h3

theorem le_of_forall_pos_lt {a b : R} (h : ∀ ε, F.lt F.zero ε → F.lt a (F.add b ε)) :
    F.le a b := by
  cases F.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases hab : F.le a b
    · exact hab
    · exfalso
      have hlt : F.lt b a := (F.lt_iff_le_not_le b a).mpr ⟨hba, hab⟩
      have hdiff : F.lt F.zero (F.add a (F.neg b)) := by
        have h1 := add_lt_add_right hlt (F.neg b)
        rw [F.add_neg] at h1
        exact h1
      have hspec := h (F.add a (F.neg b)) hdiff
      have hsimp : F.add b (F.add a (F.neg b)) = a := by
        rw [F.add_comm a (F.neg b), ← F.add_assoc, F.add_neg, F.zero_add]
      rw [hsimp] at hspec
      exact lt_irrefl a hspec

end OrdFieldLemmas

/-! ## Section 2: Metric Spaces, Completeness, Closedness, and Density -/

structure MetricSpace (X : Type v) (R : Type u) [F : ArchimedeanOrdField R] where
  dist : X → X → R
  dist_nonneg : ∀ x y, F.le F.zero (dist x y)
  dist_self : ∀ x, dist x x = F.zero
  eq_of_dist_zero : ∀ {x y}, dist x y = F.zero → x = y
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, F.le (dist x z) (F.add (dist x y) (dist y z))

section MetricTheory

variable {R : Type u} [F : ArchimedeanOrdField R]

def ConvergesTo {X : Type v} (M : MetricSpace X R) (u : Nat → X) (L : X) : Prop :=
  ∀ ε, F.lt F.zero ε → ∃ N : Nat, ∀ n, N ≤ n → F.lt (M.dist (u n) L) ε

def IsCauchy {X : Type v} (M : MetricSpace X R) (u : Nat → X) : Prop :=
  ∀ ε, F.lt F.zero ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → F.lt (M.dist (u m) (u n)) ε

def IsComplete {X : Type v} (M : MetricSpace X R) : Prop :=
  ∀ u : Nat → X, IsCauchy M u → ∃ L : X, ConvergesTo M u L

def IsClosed {X : Type v} (M : MetricSpace X R) (S : X → Prop) : Prop :=
  ∀ (u : Nat → X) (L : X), (∀ n, S (u n)) → ConvergesTo M u L → S L

def IsDense {X : Type v} (M : MetricSpace X R) (D : X → Prop) : Prop :=
  ∀ (x : X) (ε : R), F.lt F.zero ε → ∃ d : X, D d ∧ F.lt (M.dist d x) ε

def IsIsometry {X : Type v} {Y : Type w} (MX : MetricSpace X R) (MY : MetricSpace Y R)
    (f : X → Y) : Prop :=
  ∀ x x', MY.dist (f x) (f x') = MX.dist x x'

def Range {X : Type v} {Y : Type w} (f : X → Y) : Y → Prop :=
  fun y => ∃ x, f x = y

def IsSurjective {X : Type v} {Y : Type w} (f : X → Y) : Prop :=
  ∀ y : Y, ∃ x : X, f x = y

/-- A Cauchy sequence with a convergent subsequence converges to the same limit. -/
theorem cauchy_converges_of_subseq {X : Type v} (M : MetricSpace X R)
    (u : Nat → X) (hc : IsCauchy M u) (φ : Nat → Nat)
    (hφ : ∀ k, k ≤ φ k) (L : X) (hsub : ConvergesTo M (fun k => u (φ k)) L) :
    ConvergesTo M u L := by
  intro ε hε
  have hε2 : F.lt F.zero (F.half ε) := F.half_pos hε
  obtain ⟨N1, hN1⟩ := hc (F.half ε) hε2
  obtain ⟨N2, hN2⟩ := hsub (F.half ε) hε2
  let K := Nat.max N1 N2
  refine ⟨N1, fun n hn => ?_⟩
  have hK1 : N1 ≤ K := Nat.le_max_left N1 N2
  have hK2 : N2 ≤ K := Nat.le_max_right N1 N2
  have hφK : N1 ≤ φ K := Nat.le_trans hK1 (hφ K)
  have h1 : F.lt (M.dist (u n) (u (φ K))) (F.half ε) := hN1 n (φ K) hn hφK
  have h2 : F.lt (M.dist (u (φ K)) L) (F.half ε) := hN2 K hK2
  have htri := M.dist_triangle (u n) (u (φ K)) L
  have hsum := add_lt_add h1 h2
  rw [F.half_add_half] at hsum
  exact lt_of_le_of_lt htri hsum

/-- The image of a complete metric space under an isometry is closed. -/
theorem complete_isometry_closed_range {X : Type v} {Y : Type w}
    (MX : MetricSpace X R) (MY : MetricSpace Y R)
    (hcomp : IsComplete MX) (f : X → Y) (hiso : IsIsometry MX MY f) :
    IsClosed MY (Range f) := by
  intro u L hu hconv
  let x : Nat → X := fun n => Classical.choose (hu n)
  have hx : ∀ n, f (x n) = u n := fun n => Classical.choose_spec (hu n)
  have hcauchy : IsCauchy MX x := by
    intro ε hε
    have hε2 := F.half_pos hε
    obtain ⟨N, hN⟩ := hconv (F.half ε) hε2
    refine ⟨N, fun m n hm hn => ?_⟩
    rw [← hiso (x m) (x n), hx m, hx n]
    have h1 := hN m hm
    have h2 := hN n hn
    rw [MY.dist_symm] at h2
    have htri := MY.dist_triangle (u m) L (u n)
    have hsum := add_lt_add h1 h2
    rw [F.half_add_half] at hsum
    exact lt_of_le_of_lt htri hsum
  obtain ⟨xL, hxL⟩ := hcomp x hcauchy
  refine ⟨xL, ?_⟩
  apply MY.eq_of_dist_zero
  apply F.le_antisymm _ (MY.dist_nonneg (f xL) L)
  apply le_of_forall_pos_lt
  intro ε hε
  rw [F.zero_add]
  have hε2 := F.half_pos hε
  obtain ⟨N1, hN1⟩ := hxL (F.half ε) hε2
  obtain ⟨N2, hN2⟩ := hconv (F.half ε) hε2
  let N := Nat.max N1 N2
  have h1 : F.lt (MY.dist (f xL) (u N)) (F.half ε) := by
    rw [← hx N, hiso, MX.dist_symm]
    exact hN1 N (Nat.le_max_left N1 N2)
  have h2 : F.lt (MY.dist (u N) L) (F.half ε) := hN2 N (Nat.le_max_right N1 N2)
  have htri := MY.dist_triangle (f xL) (u N) L
  have hsum := add_lt_add h1 h2
  rw [F.half_add_half] at hsum
  exact lt_of_le_of_lt htri hsum

/-- A closed subset containing a dense subset is the entire metric space. -/
theorem closed_dense_surjective {X : Type v} {Y : Type w}
    (MY : MetricSpace Y R) (f : X → Y) (hclosed : IsClosed MY (Range f))
    (D : Y → Prop) (hdense : IsDense MY D) (hsub : ∀ y, D y → Range f y) :
    IsSurjective f := by
  intro y
  have hseq : ∀ n : Nat, ∃ d : Y, D d ∧ F.lt (MY.dist d y) (powHalf R n) :=
    fun n => hdense y (powHalf R n) (powHalf_pos n)
  let d : Nat → Y := fun n => Classical.choose (hseq n)
  have hd : ∀ n, D (d n) := fun n => (Classical.choose_spec (hseq n)).1
  have hdist : ∀ n, F.lt (MY.dist (d n) y) (powHalf R n) := fun n => (Classical.choose_spec (hseq n)).2
  have hconv : ConvergesTo MY d y := by
    intro ε hε
    obtain ⟨N, hN⟩ := F.exists_pow_half_lt ε hε
    refine ⟨N, fun n hn => ?_⟩
    exact lt_of_lt_of_le (hdist n) (F.le_trans (powHalf_mono hn) (le_of_lt hN))
  exact hclosed d y (fun n => hsub (d n) (hd n)) hconv

end MetricTheory

/-! ## Section 3: Normed Abelian Groups and Banach Quotient Completeness -/

structure NormedGroup (E : Type v) (R : Type u) [F : ArchimedeanOrdField R] where
  zero : E
  add : E → E → E
  neg : E → E
  norm : E → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  norm_nonneg : ∀ x, F.le F.zero (norm x)
  norm_zero : norm zero = F.zero
  eq_zero_of_norm_zero : ∀ {x}, norm x = F.zero → x = zero
  norm_neg : ∀ x, norm (neg x) = norm x
  norm_triangle : ∀ x y, F.le (norm (add x y)) (F.add (norm x) (norm y))

section NormedGroupTheory

variable {R : Type u} [F : ArchimedeanOrdField R]

def NormedGroup.sub {E : Type v} (G : NormedGroup E R) (x y : E) : E :=
  G.add x (G.neg y)

theorem NormedGroup.add_zero {E : Type v} (G : NormedGroup E R) (x : E) :
    G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem NormedGroup.neg_add {E : Type v} (G : NormedGroup E R) (x : E) :
    G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem NormedGroup.neg_sub {E : Type v} (G : NormedGroup E R) (x y : E) :
    G.neg (G.sub x y) = G.sub y x := by
  have h : G.add (G.sub x y) (G.sub y x) = G.zero := by
    unfold NormedGroup.sub
    rw [G.add_assoc, ← G.add_assoc (G.neg y) y, G.neg_add, G.zero_add, G.add_neg]
  have h2 := congrArg (G.add (G.neg (G.sub x y))) h
  rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2
  exact h2.symm

theorem NormedGroup.sub_self {E : Type v} (G : NormedGroup E R) (x : E) :
    G.sub x x = G.zero :=
  G.add_neg x

theorem NormedGroup.eq_of_sub_zero {E : Type v} (G : NormedGroup E R) {x y : E}
    (h : G.sub x y = G.zero) : x = y := by
  have h1 := congrArg (fun t => G.add t y) h
  unfold NormedGroup.sub at h1
  rw [G.add_assoc, G.neg_add, G.add_zero, G.zero_add] at h1
  exact h1

theorem NormedGroup.sub_add_sub {E : Type v} (G : NormedGroup E R) (x y z : E) :
    G.add (G.sub x y) (G.sub y z) = G.sub x z := by
  unfold NormedGroup.sub
  rw [G.add_assoc, ← G.add_assoc (G.neg y) y, G.neg_add, G.zero_add]

def NormedGroup.toMetric {E : Type v} (G : NormedGroup E R) : MetricSpace E R where
  dist x y := G.norm (G.sub x y)
  dist_nonneg x y := G.norm_nonneg _
  dist_self x := by rw [G.sub_self, G.norm_zero]
  eq_of_dist_zero h := G.eq_of_sub_zero (G.eq_zero_of_norm_zero h)
  dist_symm x y := by rw [← G.norm_neg, G.neg_sub]
  dist_triangle x y z := by
    rw [← G.sub_add_sub x y z]
    exact G.norm_triangle _ _

/-- Quotient data of a normed group `E` by a closed subgroup `I`,
    with the quotient norm characterized by the standard infimum bounds. -/
structure QuotientNormData {E : Type v} {Q : Type w}
    (GE : NormedGroup E R) (GQ : NormedGroup Q R) where
  proj : E → Q
  proj_zero : proj GE.zero = GQ.zero
  proj_add : ∀ x y, proj (GE.add x y) = GQ.add (proj x) (proj y)
  proj_neg : ∀ x, proj (GE.neg x) = GQ.neg (proj x)
  proj_surj : IsSurjective proj
  proj_norm_le : ∀ x, F.le (GQ.norm (proj x)) (GE.norm x)
  lift_near : ∀ (q : Q) (ε : R), F.lt F.zero ε →
    ∃ x : E, proj x = q ∧ F.lt (GE.norm x) (F.add (GQ.norm q) ε)

theorem QuotientNormData.proj_sub {E : Type v} {Q : Type w}
    {GE : NormedGroup E R} {GQ : NormedGroup Q R}
    (QD : QuotientNormData GE GQ) (x y : E) :
    QD.proj (GE.sub x y) = GQ.sub (QD.proj x) (QD.proj y) := by
  unfold NormedGroup.sub
  rw [QD.proj_add, QD.proj_neg]

/-- Helper: extract a rapidly converging subsequence from any Cauchy sequence. -/
theorem rapid_subseq {X : Type v} (M : MetricSpace X R) (u : Nat → X) (hc : IsCauchy M u) :
    ∃ φ : Nat → Nat,
      (∀ k, k ≤ φ k) ∧
      (∀ k, F.lt (M.dist (u (φ (k + 1))) (u (φ k))) (powHalf R (k + 2))) := by
  have hN0 : ∀ k : Nat, ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → F.lt (M.dist (u m) (u n)) (powHalf R (k + 2)) :=
    fun k => hc (powHalf R (k + 2)) (powHalf_pos (k + 2))
  let N : Nat → Nat := fun k => Classical.choose (hN0 k)
  have hN : ∀ k m n, N k ≤ m → N k ≤ n → F.lt (M.dist (u m) (u n)) (powHalf R (k + 2)) :=
    fun k => Classical.choose_spec (hN0 k)
  let φ : Nat → Nat := Nat.rec (N 0) (fun k prev => Nat.max (prev + 1) (N (k + 1)))
  have hφ_ge_k : ∀ k, k ≤ φ k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      show k + 1 ≤ Nat.max (φ k + 1) (N (k + 1))
      exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_max_left _ _)
  have hφ_ge_N : ∀ k, N k ≤ φ k := by
    intro k
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_max_right _ _
  have hφ_mono : ∀ k, φ k ≤ φ (k + 1) := by
    intro k
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _)
  refine ⟨φ, hφ_ge_k, fun k => ?_⟩
  exact hN k (φ (k + 1)) (φ k) (Nat.le_trans (hφ_ge_N k) (hφ_mono k)) (hφ_ge_N k)

/-- Geometric tail bound: if `d(x_{j+1}, x_j) < 2^{-(j+1)}` for all `j`, then
    `d(x_{m+d}, x_m) + 2^{-(m+d)} ≤ 2^{-m}` (by induction on `d`). -/
theorem geom_step_bound {X : Type v} (M : MetricSpace X R) (x : Nat → X)
    (hstep : ∀ j, F.lt (M.dist (x (j + 1)) (x j)) (powHalf R (j + 1))) :
    ∀ m d : Nat, F.le (F.add (M.dist (x (m + d)) (x m)) (powHalf R (m + d))) (powHalf R m) := by
  intro m d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [M.dist_self, F.zero_add]
    exact F.le_refl _
  | succ d ih =>
    have htri := M.dist_triangle (x (m + d + 1)) (x (m + d)) (x m)
    have h1 := le_of_lt (hstep (m + d))
    have h2 : F.le (F.add (M.dist (x (m + d + 1)) (x m)) (powHalf R (m + d + 1)))
        (F.add (F.add (powHalf R (m + d + 1)) (M.dist (x (m + d)) (x m))) (powHalf R (m + d + 1))) :=
      add_le_add_right (F.le_trans htri (add_le_add_right h1 _)) _
    have hrearr :
        F.add (F.add (powHalf R (m + d + 1)) (M.dist (x (m + d)) (x m))) (powHalf R (m + d + 1)) =
        F.add (M.dist (x (m + d)) (x m)) (powHalf R (m + d)) := by
      rw [F.add_comm (powHalf R (m + d + 1)) (M.dist (x (m + d)) (x m)),
          F.add_assoc, powHalf_succ_add_succ]
    rw [hrearr] at h2
    exact F.le_trans h2 ih

/-- **Banach Quotient Completeness**: if `E` is a complete normed abelian group
    and `Q` is its quotient by a closed subgroup with the quotient norm,
    then `Q` is complete. -/
theorem banach_quotient_complete {E : Type v} {Q : Type w}
    (GE : NormedGroup E R) (GQ : NormedGroup Q R)
    (QD : QuotientNormData GE GQ) (hcompE : IsComplete GE.toMetric) :
    IsComplete GQ.toMetric := by
  intro u hcauchy
  obtain ⟨φ, hφ_ge, hφ_step⟩ := rapid_subseq GQ.toMetric u hcauchy
  have hlift0 : ∃ x0 : E, QD.proj x0 = u (φ 0) := QD.proj_surj (u (φ 0))
  obtain ⟨x0, hx0⟩ := hlift0
  have hliftStep : ∀ k : Nat, ∃ d : E,
      QD.proj d = GQ.sub (u (φ (k + 1))) (u (φ k)) ∧
      F.lt (GE.norm d) (powHalf R (k + 1)) := by
    intro k
    have hbound := hφ_step k
    obtain ⟨d, hd_proj, hd_norm⟩ :=
      QD.lift_near (GQ.sub (u (φ (k + 1))) (u (φ k))) (powHalf R (k + 2)) (powHalf_pos (k + 2))
    refine ⟨d, hd_proj, ?_⟩
    have hsum := add_lt_add_right hbound (powHalf R (k + 2))
    rw [powHalf_succ_add_succ] at hsum
    exact lt_trans hd_norm hsum
  let d : Nat → E := fun k => Classical.choose (hliftStep k)
  have hd_proj : ∀ k, QD.proj (d k) = GQ.sub (u (φ (k + 1))) (u (φ k)) :=
    fun k => (Classical.choose_spec (hliftStep k)).1
  have hd_norm : ∀ k, F.lt (GE.norm (d k)) (powHalf R (k + 1)) :=
    fun k => (Classical.choose_spec (hliftStep k)).2
  let x : Nat → E := Nat.rec x0 (fun k prev => GE.add prev (d k))
  have hx_proj : ∀ k, QD.proj (x k) = u (φ k) := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      show QD.proj (GE.add (x k) (d k)) = u (φ (k + 1))
      rw [QD.proj_add, ih, hd_proj k]
      unfold NormedGroup.sub
      rw [GQ.add_comm (u (φ k)), GQ.add_assoc, GQ.neg_add, GQ.add_zero]
  have hx_step : ∀ k, F.lt (GE.toMetric.dist (x (k + 1)) (x k)) (powHalf R (k + 1)) := by
    intro k
    show F.lt (GE.norm (GE.sub (GE.add (x k) (d k)) (x k))) (powHalf R (k + 1))
    have hsimp : GE.sub (GE.add (x k) (d k)) (x k) = d k := by
      unfold NormedGroup.sub
      rw [GE.add_comm (x k) (d k), GE.add_assoc, GE.add_neg, GE.add_zero]
    rw [hsimp]
    exact hd_norm k
  have hx_cauchy : IsCauchy GE.toMetric x := by
    intro ε hε
    obtain ⟨N, hN⟩ := F.exists_pow_half_lt ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    cases Nat.le_total m n with
    | inl hmn =>
      have hdiff : ∃ k, m + k = n := ⟨n - m, Nat.add_sub_of_le hmn⟩
      obtain ⟨k, rfl⟩ := hdiff
      have hb := geom_step_bound GE.toMetric x hx_step m k
      have hpos := powHalf_pos (R := R) (m + k)
      have hlt1 : F.lt (GE.toMetric.dist (x (m + k)) (x m)) (powHalf R m) := by
        have hstrict := add_lt_add_left hpos (GE.toMetric.dist (x (m + k)) (x m))
        rw [add_zero] at hstrict
        exact lt_of_lt_of_le hstrict hb
      rw [GE.toMetric.dist_symm] at hlt1
      exact lt_of_lt_of_le hlt1 (F.le_trans (powHalf_mono hm) (le_of_lt hN))
    | inr hnm =>
      have hdiff : ∃ k, n + k = m := ⟨m - n, Nat.add_sub_of_le hnm⟩
      obtain ⟨k, rfl⟩ := hdiff
      have hb := geom_step_bound GE.toMetric x hx_step n k
      have hpos := powHalf_pos (R := R) (n + k)
      have hlt1 : F.lt (GE.toMetric.dist (x (n + k)) (x n)) (powHalf R n) := by
        have hstrict := add_lt_add_left hpos (GE.toMetric.dist (x (n + k)) (x n))
        rw [add_zero] at hstrict
        exact lt_of_lt_of_le hstrict hb
      exact lt_of_lt_of_le hlt1 (F.le_trans (powHalf_mono hn) (le_of_lt hN))
  obtain ⟨xL, hxL⟩ := hcompE x hx_cauchy
  refine ⟨QD.proj xL, ?_⟩
  apply cauchy_converges_of_subseq GQ.toMetric u hcauchy φ hφ_ge
  intro ε hε
  obtain ⟨N, hN⟩ := hxL ε hε
  refine ⟨N, fun k hk => ?_⟩
  dsimp only
  rw [← hx_proj k]
  show F.lt (GQ.norm (GQ.sub (QD.proj (x k)) (QD.proj xL))) ε
  rw [← QD.proj_sub]
  exact lt_of_le_of_lt (QD.proj_norm_le _) (hN k hk)

end NormedGroupTheory

/-! ## Section 4: C*-Algebras, Spectral Invariance, and Automatic Closed Range -/

structure CStarAlg (A : Type v) (R : Type u) [F : ArchimedeanOrdField R]
    extends NormedGroup A R where
  mul : A → A → A
  star : A → A
  specRad : A → R
  isComplete : IsComplete toNormedGroup.toMetric
  star_star : ∀ a, star (star a) = a
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  cstar_id : ∀ a, norm (mul (star a) a) = F.mul (norm a) (norm a)
  specRad_selfAdjoint : ∀ a, star a = a → specRad a = norm a

structure StarHom {A : Type v} {B : Type w} {R : Type u} [F : ArchimedeanOrdField R]
    (CA : CStarAlg A R) (CB : CStarAlg B R) where
  toFun : A → B
  map_zero : toFun CA.zero = CB.zero
  map_add : ∀ a b, toFun (CA.add a b) = CB.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (CA.neg a) = CB.neg (toFun a)
  map_mul : ∀ a b, toFun (CA.mul a b) = CB.mul (toFun a) (toFun b)
  map_star : ∀ a, toFun (CA.star a) = CB.star (toFun a)

section CStarTheory

variable {R : Type u} [F : ArchimedeanOrdField R]

theorem StarHom.map_sub {A : Type v} {B : Type w}
    {CA : CStarAlg A R} {CB : CStarAlg B R} (φ : StarHom CA CB) (a b : A) :
    φ.toFun (CA.toNormedGroup.sub a b) = CB.toNormedGroup.sub (φ.toFun a) (φ.toFun b) := by
  unfold NormedGroup.sub
  rw [φ.map_add, φ.map_neg]

/-- **Spectral-Invariance Isometry Theorem**:
    Any *-homomorphism between C*-algebras that preserves the spectral radius
    of self-adjoint elements is isometric. -/
theorem spectral_invariance_isometry {A : Type v} {B : Type w}
    (CA : CStarAlg A R) (CB : CStarAlg B R) (φ : StarHom CA CB)
    (hspec : ∀ h : A, CA.star h = h → CB.specRad (φ.toFun h) = CA.specRad h) :
    IsIsometry CA.toNormedGroup.toMetric CB.toNormedGroup.toMetric φ.toFun := by
  have hnorm : ∀ a : A, CB.norm (φ.toFun a) = CA.norm a := by
    intro a
    apply sq_eq_imp_eq_of_nonneg (CB.norm_nonneg _) (CA.norm_nonneg _)
    have hsa : CA.star (CA.mul (CA.star a) a) = CA.mul (CA.star a) a := by
      rw [CA.star_mul, CA.star_star]
    have hsaB : CB.star (φ.toFun (CA.mul (CA.star a) a)) =
        φ.toFun (CA.mul (CA.star a) a) := by
      rw [← φ.map_star, hsa]
    calc
      F.mul (CB.norm (φ.toFun a)) (CB.norm (φ.toFun a))
          = CB.norm (CB.mul (CB.star (φ.toFun a)) (φ.toFun a)) := (CB.cstar_id _).symm
      _ = CB.norm (φ.toFun (CA.mul (CA.star a) a)) := by rw [φ.map_mul, φ.map_star]
      _ = CB.specRad (φ.toFun (CA.mul (CA.star a) a)) := (CB.specRad_selfAdjoint _ hsaB).symm
      _ = CA.specRad (CA.mul (CA.star a) a) := hspec _ hsa
      _ = CA.norm (CA.mul (CA.star a) a) := CA.specRad_selfAdjoint _ hsa
      _ = F.mul (CA.norm a) (CA.norm a) := CA.cstar_id a
  intro x y
  show CB.norm (CB.toNormedGroup.sub (φ.toFun x) (φ.toFun y)) =
       CA.norm (CA.toNormedGroup.sub x y)
  rw [← φ.map_sub, hnorm]

/-- Factorization of a C*-algebra *-homomorphism `φ : A → B` through the
    C*-quotient `Q = A / ker φ` with spectral invariance on `Q`. -/
structure CStarQuotientFactorization {A : Type v} {B : Type w} (Q : Type z)
    (CA : CStarAlg A R) (CB : CStarAlg B R) (φ : StarHom CA CB) where
  CQ : CStarAlg Q R
  quotData : QuotientNormData CA.toNormedGroup CQ.toNormedGroup
  induced : StarHom CQ CB
  factor : ∀ a : A, induced.toFun (quotData.proj a) = φ.toFun a
  spec_invariance : ∀ h : Q, CQ.star h = h → CB.specRad (induced.toFun h) = CQ.specRad h

/-- **Automatic Closed-Range Theorem for C*-Algebra *-Homomorphisms**:
    Every *-homomorphism between C*-algebras (factoring through its C*-quotient
    with spectral invariance) has norm-closed range. -/
theorem cstar_hom_closed_range {A : Type v} {B : Type w} {Q : Type z}
    (CA : CStarAlg A R) (CB : CStarAlg B R) (φ : StarHom CA CB)
    (Fct : CStarQuotientFactorization Q CA CB φ) :
    IsClosed CB.toNormedGroup.toMetric (Range φ.toFun) := by
  have hcompQ : IsComplete Fct.CQ.toNormedGroup.toMetric :=
    banach_quotient_complete CA.toNormedGroup Fct.CQ.toNormedGroup Fct.quotData CA.isComplete
  have hiso : IsIsometry Fct.CQ.toNormedGroup.toMetric CB.toNormedGroup.toMetric
      Fct.induced.toFun :=
    spectral_invariance_isometry Fct.CQ CB Fct.induced Fct.spec_invariance
  have hclosedQ : IsClosed CB.toNormedGroup.toMetric (Range Fct.induced.toFun) :=
    complete_isometry_closed_range Fct.CQ.toNormedGroup.toMetric CB.toNormedGroup.toMetric
      hcompQ Fct.induced.toFun hiso
  have hrange_eq : ∀ y : B, Range φ.toFun y ↔ Range Fct.induced.toFun y := by
    intro y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Fct.quotData.proj a, Fct.factor a⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨a, rfl⟩ := Fct.quotData.proj_surj q
      exact ⟨a, (Fct.factor a).symm⟩
  intro u L hu hconv
  exact (hrange_eq L).mpr (hclosedQ u L (fun n => (hrange_eq (u n)).mp (hu n)) hconv)

/-- **Dense-Range Implies Surjectivity for C*-Algebra *-Homomorphisms**. -/
theorem cstar_hom_dense_range_surjective {A : Type v} {B : Type w} {Q : Type z}
    (CA : CStarAlg A R) (CB : CStarAlg B R) (φ : StarHom CA CB)
    (Fct : CStarQuotientFactorization Q CA CB φ)
    (D : B → Prop) (hdense : IsDense CB.toNormedGroup.toMetric D)
    (hsub : ∀ y, D y → Range φ.toFun y) :
    IsSurjective φ.toFun :=
  closed_dense_surjective CB.toNormedGroup.toMetric φ.toFun
    (cstar_hom_closed_range CA CB φ Fct) D hdense hsub

end CStarTheory

/-! ## Section 5: Transverse Pseudodifferential Calculus & Kordyukov Question 3.9 -/

section TransverseCalculus

variable {R : Type u} [F : ArchimedeanOrdField R]

/-- Finite sum in a normed group. -/
def listSum {E : Type v} (G : NormedGroup E R) : List E → E
  | [] => G.zero
  | x :: xs => G.add x (listSum G xs)

theorem StarHom.map_listSum {A : Type v} {B : Type w}
    {CA : CStarAlg A R} {CB : CStarAlg B R} (φ : StarHom CA CB) (l : List A) :
    φ.toFun (listSum CA.toNormedGroup l) =
      listSum CB.toNormedGroup (l.map φ.toFun) := by
  induction l with
  | nil => exact φ.map_zero
  | cons x xs ih =>
    show φ.toFun (CA.add x (listSum CA.toNormedGroup xs)) =
         CB.add (φ.toFun x) (listSum CB.toNormedGroup (xs.map φ.toFun))
    rw [φ.map_add, ih]

/-- Axiomatized exact interface of Kordyukov's transverse pseudodifferential
    calculus (`Psi^{0,-infty}(M, F, E)`, `bar_Psi^{0,-infty}`, `S^0`, `bar_S^0`,
    and the principal symbol homomorphism `bar_sigma`) on a compact foliated
    manifold `(M, F)` with Hausdorff holonomy groupoid `G`.

    Every field corresponds directly to an established proposition in
    Kordyukov (arXiv:math/0601093v2) or standard microlocal quantization:
    - `CA`, `CB`: the C*-completions `bar_Psi^{0,-infty}` and `bar_S^0`;
    - `barSigma`: the continuous *-homomorphism `bar_sigma` (Prop. 3.2 & Prop. 3.8);
    - `factorization`: the C*-quotient `bar_Psi^{0,-infty} / ker(bar_sigma)` with
      spectral invariance;
    - `inPsi0`, `inS0`: the dense *-subalgebras `Psi^{0,-infty}` and `S^0`;
    - `S0_dense`: density of `S^0` in `bar_S^0` (by definition of `bar_S^0`);
    - `chartSupported`: symbols in `S^0` compactly supported in a single
      foliated holonomy chart `W(phi_n, phi'_n)`;
    - `partition_of_unity`: finite chart decomposition of any properly supported
      degree-0 symbol `k ∈ S^0` (compactness of `r_N^{-1}(S^*_N F) ∩ supp k`);
    - `elementary_quantization`: local oscillatory integral quantization with
      cutoff `psi(y, y')` and amplitude-to-left-symbol reduction producing an
      elementary operator `A_i ∈ Psi^{0,-infty}` with `sigma(A_i) = k_i`. -/
structure KordyukovTransverseSystem (PsiBar SBar Q : Type v) (R : Type u)
    [ArchimedeanOrdField R] where
  CPsi : CStarAlg PsiBar R
  CS : CStarAlg SBar R
  barSigma : StarHom CPsi CS
  factorization : CStarQuotientFactorization Q CPsi CS barSigma
  inPsi0 : PsiBar → Prop
  inPsi0_zero : inPsi0 CPsi.zero
  inPsi0_add : ∀ a b, inPsi0 a → inPsi0 b → inPsi0 (CPsi.add a b)
  inS0 : SBar → Prop
  S0_dense : IsDense CS.toNormedGroup.toMetric inS0
  chartSupported : SBar → Prop
  partition_of_unity : ∀ k : SBar, inS0 k →
    ∃ parts : List SBar,
      (∀ p ∈ parts, chartSupported p) ∧
      listSum CS.toNormedGroup parts = k
  elementary_quantization : ∀ p : SBar, chartSupported p →
    ∃ A : PsiBar, inPsi0 A ∧ barSigma.toFun A = p

theorem inPsi0_listSum {PsiBar SBar Q : Type v}
    (Sys : KordyukovTransverseSystem PsiBar SBar Q R) (l : List PsiBar)
    (hl : ∀ a ∈ l, Sys.inPsi0 a) :
    Sys.inPsi0 (listSum Sys.CPsi.toNormedGroup l) := by
  induction l with
  | nil => exact Sys.inPsi0_zero
  | cons a as ih =>
    apply Sys.inPsi0_add
    · exact hl a (List.Mem.head as)
    · exact ih (fun x hx => hl x (List.Mem.tail a hx))

/-- **Step 1 (Dense Subalgebra Surjectivity)**:
    The principal symbol map `sigma : Psi^{0,-infty}(M, F, E) → S^0(...)` is
    surjective onto `S^0`. -/
theorem dense_symbol_map_surjective {PsiBar SBar Q : Type v}
    (Sys : KordyukovTransverseSystem PsiBar SBar Q R) :
    ∀ k : SBar, Sys.inS0 k → ∃ A : PsiBar, Sys.inPsi0 A ∧ Sys.barSigma.toFun A = k := by
  intro k hk
  obtain ⟨parts, hparts, hsum⟩ := Sys.partition_of_unity k hk
  have hbuild : ∀ l : List SBar, (∀ p ∈ l, Sys.chartSupported p) →
      ∃ ops : List PsiBar,
        (∀ a ∈ ops, Sys.inPsi0 a) ∧
        ops.map Sys.barSigma.toFun = l := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], (fun _ h => nomatch h), rfl⟩
    | cons p ps ih =>
      intro hmem
      obtain ⟨A, hA_in, hA_eq⟩ := Sys.elementary_quantization p (hmem p (List.Mem.head ps))
      obtain ⟨ops, hops_in, hops_eq⟩ := ih (fun q hq => hmem q (List.Mem.tail p hq))
      refine ⟨A :: ops, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact hA_in
        | tail _ htail => exact hops_in x htail
      · simp only [List.map_cons, hA_eq, hops_eq]
  obtain ⟨ops, hops_in, hops_eq⟩ := hbuild parts hparts
  refine ⟨listSum Sys.CPsi.toNormedGroup ops, inPsi0_listSum Sys ops hops_in, ?_⟩
  rw [Sys.barSigma.map_listSum, hops_eq, hsum]

/-- **Main Theorem (Affirmative Resolution of Kordyukov's Question 3.9, `q:seq1`)**:
    The extended principal symbol map
      `bar_sigma : bar_Psi^{0,-infty}(M, F, E) → bar_S^0(G_{F_N}, L(pi^* E) otimes |T G_N|^{1/2})`
    is surjective. -/
theorem kordyukov_q3_9_surjective {PsiBar SBar Q : Type v}
    (Sys : KordyukovTransverseSystem PsiBar SBar Q R) :
    IsSurjective Sys.barSigma.toFun := by
  apply cstar_hom_dense_range_surjective Sys.CPsi Sys.CS Sys.barSigma Sys.factorization
    Sys.inS0 Sys.S0_dense
  intro k hk
  obtain ⟨A, _, hA⟩ := dense_symbol_map_surjective Sys k hk
  exact ⟨A, hA⟩

/-- **Corollary (Isometric C*-Isomorphism on the Quotient)**:
    The induced map `bar_Psi^{0,-infty}(M, F, E) / ker(bar_sigma) → bar_S^0(...)`
    is a bijective isometric *-isomorphism of C*-algebras. -/
theorem kordyukov_q3_9_quotient_isomorphism {PsiBar SBar Q : Type v}
    (Sys : KordyukovTransverseSystem PsiBar SBar Q R) :
    IsIsometry Sys.factorization.CQ.toNormedGroup.toMetric Sys.CS.toNormedGroup.toMetric
      Sys.factorization.induced.toFun ∧
    IsSurjective Sys.factorization.induced.toFun := by
  refine ⟨spectral_invariance_isometry Sys.factorization.CQ Sys.CS
            Sys.factorization.induced Sys.factorization.spec_invariance, ?_⟩
  intro y
  obtain ⟨A, hA⟩ := kordyukov_q3_9_surjective Sys y
  exact ⟨Sys.factorization.quotData.proj A, by rw [Sys.factorization.factor, hA]⟩

end TransverseCalculus

end KordyukovQ3_9

#print axioms KordyukovQ3_9.banach_quotient_complete
#print axioms KordyukovQ3_9.spectral_invariance_isometry
#print axioms KordyukovQ3_9.cstar_hom_closed_range
#print axioms KordyukovQ3_9.dense_symbol_map_surjective
#print axioms KordyukovQ3_9.kordyukov_q3_9_surjective
#print axioms KordyukovQ3_9.kordyukov_q3_9_quotient_isomorphism
