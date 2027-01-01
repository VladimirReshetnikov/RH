import IPRADerivations.Algebra.FiniteAlgebra.CyclicRing
import IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingDilation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicPeriodEmbedding
import IPRADerivations.Algebra.FiniteAlgebra.RationalVectorSum
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction
import IPRADerivations.Foundations.FilteredParameters
import IPRADerivations.Combinatorics.FiniteRetraction
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.InductTactics

/-! # Cyclic vector sums and iterated cyclic vector products in iPRA

General algebraic layer over `CyclicRing`, `RationalVectorSum`, `CyclicPeriodEmbedding`,
`CyclicRingConjugation`, `CyclicRingDilation`, and `RationalFiniteFubini` /
`RationalPermutationSum` (`0` direct or transitive `AnalyticNumberTheory/GRH/` imports;
default `maxHeartbeats = 200000`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Conditional `itePos` and `le one d` cyclic-ring laws**:
   - `itePos` with `itePos_{zero,succ,of_one_le,of_ne_zero,congr}`.
   - Canonical-code helpers `reduce_{zero,basis_zero,scale,vectorSum}` and
     `cyclic_product_scale_{left,right}`, `rationalScale_{mul_scale,one,zero_vec}`.
   - Dimension-`le one d` upgrades (unifying `d = 1` and `le two d`):
     `cyclic_conjugate_{basis_zero,product_of_one_le,scale_of_one_le}`,
     `dilate_{basis_zero_of_one_le,product_of_one_le,scale_of_one_le}`.
2. **Section 2 — Bounded cyclic vector sums (`rationalVectorSum`)**:
   - Coordinate readout and extensionality: `rationalVectorSum_{at,eq_of_entries}`.
   - Congruence, zero, constant, split, scaling, and product distributivity:
     `rationalVectorSum_{congr,zero_of_all_zero,const,split_at,scale,mul_left,mul_right}`.
   - Fubini swap, permutation reindexing, filtered bijection transport, grid product,
     and linear-operator commutation:
     `rationalVectorSum_{fubini,reindex_perm,filtered_rank_sum,filtered_eq,grid_product}`,
     `embedVector_vectorSum`, `dilate_vectorSum`, `conjugate_vectorSum`.
3. **Section 3 — Iterated cyclic vector products (`cyclicVecProd`)**:
   - `cyclicVecProd_{zero,succ,reduce,congr,one_of_all_one,split_at,mul_distrib}`.
   - `cyclicVecProd_{extract_factor,row_collapse,natScale_basis,conjugate,dilate,mul_eigen,reindex_perm}`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicVectorAlgebra

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
  (times subst_times reduce subst_reduce reduce_at reduce_product reduce_add reduce_twice
   reduce_times Carrier ofVector of_eq of_congr of_exact of_zero of_one
   of_add of_times of_reduce product_eq dilate_reduce)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalArithmetic
  (add subst_add multiply subst_multiply recode subst_recode add_guard multiply_guard)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_congr multiply_congr multiply_associative multiply_commutative multiply_add)
open LeanProofs.IPRA.Analysis.RationalDivision
  (multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
   multiply_recode_left multiply_recode_right add_zero_right
   recode_eq_of_rationalEq rationalEq_of_eq)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero scalarOne)
open LeanProofs.IPRA.Analysis.RationalNormalForm
  (wellFormed normalize_well_formed normalize_fixed_point)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (integerCode)
open LeanProofs.IPRA.Analysis.RationalSignedInteger
  (natCode subst_natCode natCode_add natCode_multiply natCode_congr normalize_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank rank_zero rank_succ rank_lt_size sel sel_spec sel_rank
   retractsVia subst_retractsVia retractsVia_at rank_eq_via)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private dilateBody from IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
open private cyclicConvRationalBody cyclicConvRationalBody_at from IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution and arithmetic helpers -/

private theorem subst_rank_local {k r : ℕ} (σ : Fin k → PTm r) (K : PTm 2) (x p : PTm k) :
    Syn.subst σ (rank K x p) = rank K (Syn.subst σ x) (Syn.subst σ p) := by
  simp only [rank, subst_ap2]

private theorem subst_sel_local {k r : ℕ} (σ : Fin k → PTm r) (K : PTm 2) (idx P p : PTm k) :
    Syn.subst σ (sel K idx P p) = sel K (Syn.subst σ idx) (Syn.subst σ P) (Syn.subst σ p) := by
  simp only [sel, LeanProofs.IPRA.Foundations.BoundedReflection.wit,
    LeanProofs.IPRA.Search.mu, subst_ap2, subst_pairT]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := PTm.subst_num σ 1

private theorem subst_two_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (two : PTm k) = two := PTm.subst_num σ 2

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [quo, subst_ap2]

private theorem subst_gcd_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) :=
  Gcd.subst_gcd σ a b

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem shift_eq_subst {k : ℕ} (t : PTm k) :
    Syn.shift t = Syn.subst (fun i : Fin k => var i.succ) t := rfl

private theorem subst_inst_shift_2 {k : ℕ} (t : PTm (k + 1)) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin (k + 1) => var i.succ) (Syn.subst (fun i : Fin k => var i.succ) u)) =
      Syn.subst (fun i : Fin k => var i.succ) u :=
  Syn.subst_inst_shift t (Syn.subst (fun i : Fin k => var i.succ) u)

private theorem subst_inst_up_shift_2 {k : ℕ} (t : PTm (k + 1)) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.subst (fun i : Fin k => var i.succ) u)) =
      Syn.subst (fun i : Fin k => var i.succ) u := by
  rw [Syn.subst_subst, Syn.subst_subst]
  congr 1

private theorem subst_up_shift_shift {k : ℕ} (u : PTm k) :
    Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.subst (fun i : Fin k => var i.succ) u) =
      Syn.subst (fun i : Fin (k + 1) => var i.succ) (Syn.subst (fun i : Fin k => var i.succ) u) :=
  Syn.subst_up_shift _ u

private theorem subst_inst_up_up_shift_2 {k : ℕ} (t : PTm (k + 2)) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (Syn.up (fun i : Fin (k + 1) => var i.succ))
      (Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.subst (fun i : Fin k => var i.succ) u))) =
      Syn.subst (fun i : Fin (k + 1) => var i.succ) (Syn.subst (fun i : Fin k => var i.succ) u) := by
  rw [subst_up_shift_shift, subst_up_shift_shift, ← shift_eq_subst, Syn.subst_inst_shift]

private theorem sg_of_zero_local {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Signum.sg a ≐ zero := by
  have h1 : Γ ⊢[PRAAx] LeanProofs.IPRA.Signum.sg a ≐ LeanProofs.IPRA.Signum.sg zero :=
    congrMonus (.eqRefl one) (congrMonus (.eqRefl one) h)
  exact h1.eqTrans LeanProofs.IPRA.Signum.sg_zero

private theorem sg_of_ne_local {a : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ zero)) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Signum.sg a ≐ one := by
  refine .orE (zero_or_succ a) ?_ ?_
  · exact .botE _ (h.wk.impE Prf.hyp0)
  · have h1 : ((a ≐ succ (pred a)) :: Γ) ⊢[PRAAx] LeanProofs.IPRA.Signum.sg a ≐ LeanProofs.IPRA.Signum.sg (succ (pred a)) :=
      congrMonus (.eqRefl one) (congrMonus (.eqRefl one) Prf.hyp0)
    exact h1.eqTrans (LeanProofs.IPRA.Signum.sg_succ (pred a))

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem pair_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_pairT]

private theorem rem_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] rem a₁ b₁ ≐ rem a₂ b₂ :=
  congrAp2 remF ha hb

private theorem times_congr {d₁ d₂ X₁ X₂ Y₁ Y₂ : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hX : Γ ⊢[PRAAx] X₁ ≐ X₂) (hY : Γ ⊢[PRAAx] Y₁ ≐ Y₂) :
    Γ ⊢[PRAAx] times d₁ X₁ Y₁ ≐ times d₂ X₂ Y₂ := by
  ipra_congr (times (var 0) (var 1) (var 2) : PTm 3)
    with [hd, hX, hY] using [subst_times]

private theorem rationalAdd_congr {d₁ d₂ X₁ X₂ Y₁ Y₂ : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hX : Γ ⊢[PRAAx] X₁ ≐ X₂) (hY : Γ ⊢[PRAAx] Y₁ ≐ Y₂) :
    Γ ⊢[PRAAx] rationalAdd d₁ X₁ Y₁ ≐ rationalAdd d₂ X₂ Y₂ := by
  ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
    with [hd, hX, hY] using [subst_rationalAdd]

private theorem rationalScale_congr {d₁ d₂ α₁ α₂ X₁ X₂ : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hα : Γ ⊢[PRAAx] α₁ ≐ α₂) (hX : Γ ⊢[PRAAx] X₁ ≐ X₂) :
    Γ ⊢[PRAAx] rationalScale d₁ α₁ X₁ ≐ rationalScale d₂ α₂ X₂ := by
  ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
    with [hd, hα, hX] using [subst_rationalScale]

private theorem reduce_congr {d X₁ X₂ : PTm n} (hX : Γ ⊢[PRAAx] X₁ ≐ X₂) :
    Γ ⊢[PRAAx] reduce d X₁ ≐ reduce d X₂ := by
  ipra_congr (reduce (var 0) (var 1) : PTm 2)
    with [.eqRefl d, hX] using [subst_reduce]

private theorem recode_congr_local {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] recode a ≐ recode b := by
  ipra_congr (recode (var 0) : PTm 1) with [h] using [subst_recode]

private theorem natCode_wf (a : PTm n) : Γ ⊢[PRAAx] wellFormed (natCode a) :=
  normalize_well_formed (ZT.ofNat a) one (le_refl one)

private theorem recode_natCode_id (a : PTm n) : Γ ⊢[PRAAx] recode (natCode a) ≐ natCode a :=
  normalize_fixed_point (natCode a) (natCode_wf a)

private theorem natCode_zero_eq_scalarZero : Γ ⊢[PRAAx] (natCode zero : PTm n) ≐ scalarZero :=
  .eqRefl _

private theorem natCode_one_eq_scalarOne : Γ ⊢[PRAAx] (natCode one : PTm n) ≐ scalarOne :=
  .eqRefl _

private theorem integerCode_zero_eq_natCode_zero :
    Γ ⊢[PRAAx] integerCode (ZT.natLit 0) ≐ (natCode zero : PTm n) :=
  (normalize_one (ZT.ofNat zero)).eqSymm

private theorem rem_one_eq_zero (x : PTm n) : Γ ⊢[PRAAx] rem x one ≐ zero := by
  have hlt : Γ ⊢[PRAAx] lt (rem x one) one := (div_mod_at (x := x) (.eqRefl one)).andE₂
  exact le_antisymm (Common.le_of_lt_succ hlt) (zero_le _)

private theorem lt_one_eq_zero {c : PTm n} (hc : Γ ⊢[PRAAx] lt c one) :
    Γ ⊢[PRAAx] c ≐ zero :=
  le_antisymm (Common.le_of_lt_succ hc) (zero_le _)

private theorem eq_one_of_le_one_lt_two {d : PTm n}
    (h1 : Γ ⊢[PRAAx] le one d) (h2 : Γ ⊢[PRAAx] lt d two) :
    Γ ⊢[PRAAx] d ≐ one :=
  le_antisymm (Common.le_of_lt_succ h2) h1

private theorem rem_lt_of_one_le {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (x : PTm n) :
    Γ ⊢[PRAAx] lt (rem x d) d :=
  (div_mod_at (x := x) (Common.pos_of_one_le hd)).andE₂

private theorem pair_rem_local {a b M : PTm n} (ha : Γ ⊢[PRAAx] lt a M) :
    Γ ⊢[PRAAx] rem (a + M * b) M ≐ a := by
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) :=
    Common.pos_of_one_le (lt_of_lt_of_le Order.zero_lt_one (lt_of_le_of_lt (zero_le a) ha))
  exact (rem_congr ((add_comm a (M * b)).eqTrans (congrAdd (mul_comm M b) (.eqRefl a))) (.eqRefl M)).eqTrans
    (LeanProofs.IPRA.Foundations.FiniteSetExponential.pair_snd (i := b) hM ha)

private theorem pair_quo_local {a b M : PTm n} (ha : Γ ⊢[PRAAx] lt a M) :
    Γ ⊢[PRAAx] quo (a + M * b) M ≐ b := by
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) :=
    Common.pos_of_one_le (lt_of_lt_of_le Order.zero_lt_one (lt_of_le_of_lt (zero_le a) ha))
  exact (congrAp2 quoF ((add_comm a (M * b)).eqTrans (congrAdd (mul_comm M b) (.eqRefl a))) (.eqRefl M)).eqTrans
    (LeanProofs.IPRA.Foundations.FiniteSetExponential.pair_fst (i := b) hM ha)

private theorem shift_gcd_one {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx]
      gcd (Syn.subst (fun k => var k.succ) a) (Syn.subst (fun k => var k.succ) b) ≐ one := by
  simpa only [Fm.shift, Fm.subst_eq, subst_gcd_local, subst_one_local] using Prf.shift h

private theorem multiply_add_right_local (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply (add a b) c ≐ add (multiply a c) (multiply b c) :=
  (multiply_commutative (add a b) c).eqTrans
    ((multiply_add c a b).eqTrans
      (add_congr (multiply_commutative c a) (multiply_commutative c b)))

private theorem multiply_one_right_wf {a : PTm n} (ha : Γ ⊢[PRAAx] wellFormed a) :
    Γ ⊢[PRAAx] multiply a (natCode one) ≐ a :=
  (multiply_one_right a).eqTrans (normalize_fixed_point a ha)

private theorem multiply_one_left_wf {a : PTm n} (ha : Γ ⊢[PRAAx] wellFormed a) :
    Γ ⊢[PRAAx] multiply (natCode one) a ≐ a :=
  (multiply_one_left a).eqTrans (normalize_fixed_point a ha)

/-! ## Section 1 — Conditional `itePos` and `le one d` cyclic-ring laws -/

/-- Primitive-recursive conditional: returns `x` when `c ≥ 1` and `y` when `c = 0`. -/
def itePos (c x y : PTm n) : PTm n :=
  ap2 (rec2 (fstT (var 0)) (sndT (var 2))) c (pairT y x)

ipra_subst itePos [subst_ap2, subst_pairT]

theorem itePos_zero (x y : PTm n) :
    Γ ⊢[PRAAx] itePos zero x y ≐ y := by
  unfold itePos
  refine (rec2_zero _ _ _).eqTrans ?_
  simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
  exact fst_pair y x

theorem itePos_succ (k x y : PTm n) :
    Γ ⊢[PRAAx] itePos (succ k) x y ≐ x := by
  unfold itePos
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact snd_pair y x

theorem itePos_congr {c₁ c₂ x₁ x₂ y₁ y₂ : PTm n}
    (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) (hy : Γ ⊢[PRAAx] y₁ ≐ y₂) :
    Γ ⊢[PRAAx] itePos c₁ x₁ y₁ ≐ itePos c₂ x₂ y₂ := by
  ipra_congr (itePos (var 0) (var 1) (var 2) : PTm 3)
    with [hc, hx, hy] using [subst_itePos]

theorem itePos_of_one_le {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) (x y : PTm n) :
    Γ ⊢[PRAAx] itePos c x y ≐ x :=
  (itePos_congr (Common.pos_of_one_le hc) (.eqRefl x) (.eqRefl y)).eqTrans (itePos_succ (pred c) x y)

theorem itePos_of_ne_zero {c : PTm n} (hc : Γ ⊢[PRAAx] neg (c ≐ zero)) (x y : PTm n) :
    Γ ⊢[PRAAx] itePos c x y ≐ x := by
  refine .orE (zero_or_succ c) ?_ ?_
  · exact .botE _ (hc.wk.impE Prf.hyp0)
  · exact (itePos_congr Prf.hyp0 (.eqRefl x) (.eqRefl y)).eqTrans (itePos_succ (pred c) x y)

theorem reduce_zero (d : PTm n) :
    Γ ⊢[PRAAx] reduce d (rationalZero d) ≐ rationalZero d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d] using [subst_reduce, subst_rationalZero]
  exact (reduce_at (rationalZero d') hc).eqTrans
    ((recode_congr_local (rational_zero_at d' c hc)).eqTrans
      ((recode_natCode_id zero).eqTrans (rational_zero_at d' c hc).eqSymm))

theorem reduce_basis_zero (d : PTm n) :
    Γ ⊢[PRAAx] reduce d (rationalBasis d zero) ≐ rationalBasis d zero := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d] using [subst_reduce, subst_rationalBasis]
  exact (reduce_at (rationalBasis d' zero) hc).eqTrans
    ((recode_congr_local (rational_basis_at d' zero c hc)).eqTrans
      ((recode_natCode_id (eqb c zero)).eqTrans (rational_basis_at d' zero c hc).eqSymm))

theorem reduce_scale (d α X : PTm n) :
    Γ ⊢[PRAAx] reduce d (rationalScale d α X) ≐ rationalScale d α X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d, α, X] using [subst_reduce, subst_rationalScale]
  exact (reduce_at (rationalScale d' α' X') hc).eqTrans
    ((recode_congr_local (rational_scale_at d' α' X' c hc)).eqTrans
      ((normalize_fixed_point _ (multiply_guard α' (entry X' c))).eqTrans
        (rational_scale_at d' α' X' c hc).eqSymm))

theorem reduce_vectorSum (f : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] reduce d (rationalVectorSum f d N x) ≐ rationalVectorSum f d N x := by
  ipra_induct N using [subst_reduce, subst_rationalVectorSum]
  · exact (reduce_congr (rational_vector_sum_zero f d x)).eqTrans
      ((reduce_zero d).eqTrans (rational_vector_sum_zero f d x).eqSymm)
  · ipra_scope k sh Δ shifting [d, x]
    have hstep := rational_vector_sum_succ (Γ := Δ) f d' k x'
    exact (reduce_congr hstep).eqTrans ((reduce_add d' _ _).eqTrans hstep.eqSymm)

theorem cyclic_product_scale_right (d α X Y : PTm n) :
    Γ ⊢[PRAAx] times d X (rationalScale d α Y) ≐ rationalScale d α (times d X Y) :=
  rational_product_scale_right (cyclicTensor d) d X α Y

theorem cyclic_product_scale_left (d α X Y : PTm n) :
    Γ ⊢[PRAAx] times d (rationalScale d α X) Y ≐ rationalScale d α (times d X Y) :=
  (cyclic_product_comm d (rationalScale d α X) Y).eqTrans
    ((cyclic_product_scale_right d α Y X).eqTrans
      (rationalScale_congr (.eqRefl d) (.eqRefl α) (cyclic_product_comm d Y X)))

theorem rationalScale_mul_scale (d α β X : PTm n) :
    Γ ⊢[PRAAx] rationalScale d α (rationalScale d β X) ≐ rationalScale d (multiply α β) X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d, α, β, X] using [subst_rationalScale, subst_multiply]
  exact (rational_scale_at d' α' _ c hc).eqTrans
    ((multiply_congr (.eqRefl α') (rational_scale_at d' β' X' c hc)).eqTrans
      ((multiply_associative α' β' (entry X' c)).eqSymm.eqTrans
        (rational_scale_at d' (multiply α' β') X' c hc).eqSymm))

theorem rationalScale_one (d X : PTm n) (hX : Γ ⊢[PRAAx] reduce d X ≐ X) :
    Γ ⊢[PRAAx] rationalScale d (natCode one) X ≐ X := by
  have h1 : Γ ⊢[PRAAx] rationalScale d (natCode one) X ≐ reduce d X := by
    refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨vectorBody, _, rfl⟩ ?_
    ipra_bind c hc shifting [d, X] using [subst_rationalScale, subst_natCode, subst_reduce]
    exact (rational_scale_at d' (natCode one) X' c hc).eqTrans
      ((multiply_one_left (entry X' c)).eqTrans (reduce_at X' hc).eqSymm)
  exact h1.eqTrans hX

theorem rationalScale_zero_vec (d X : PTm n) :
    Γ ⊢[PRAAx] rationalScale d (natCode zero) X ≐ rationalZero d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d, X] using [subst_rationalScale, subst_natCode, subst_rationalZero]
  exact (rational_scale_at d' (natCode zero) X' c hc).eqTrans
    ((multiply_zero_left (entry X' c)).eqTrans (rational_zero_at d' c hc).eqSymm)

theorem rationalScale_add_scalar (d α β X : PTm n) :
    Γ ⊢[PRAAx] rationalScale d (add α β) X ≐
      rationalAdd d (rationalScale d α X) (rationalScale d β X) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d, α, β, X] using [subst_rationalScale, subst_add, subst_rationalAdd]
  exact (rational_scale_at d' (add α' β') X' c hc).eqTrans
    ((multiply_add_right_local α' β' (entry X' c)).eqTrans
      ((add_congr (rational_scale_at d' α' X' c hc).eqSymm
                  (rational_scale_at d' β' X' c hc).eqSymm).eqTrans
        (rational_add_at d' _ _ c hc).eqSymm))

private theorem vec_eq_of_dim_one {d X Y : PTm n} (hd1 : Γ ⊢[PRAAx] d ≐ one)
    (hX : Γ ⊢[PRAAx] reduce d X ≐ X) (hY : Γ ⊢[PRAAx] reduce d Y ≐ Y)
    (h0 : Γ ⊢[PRAAx] entry X zero ≐ entry Y zero) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have h1 : Γ ⊢[PRAAx] reduce d X ≐ reduce d Y := by
    refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody, _, rfl⟩ ⟨vectorBody, _, rfl⟩ ?_
    ipra_bind c hc with [hd1, h0] shifting [d, X, Y] using [subst_reduce]
    have hc0 : _ ⊢[PRAAx] c ≐ zero := lt_one_eq_zero (lt_congr (.eqRefl c) hd1 hc)
    have hz : _ ⊢[PRAAx] lt zero d' := lt_congr (.eqRefl zero) hd1.eqSymm Order.zero_lt_one
    exact (entry_congr (.eqRefl _) hc0).eqTrans
      ((reduce_at X' hz).eqTrans
        ((recode_congr_local h0).eqTrans
          ((reduce_at Y' hz).eqSymm.eqTrans
            (entry_congr (.eqRefl _) hc0.eqSymm))))
  exact hX.eqSymm.eqTrans (h1.eqTrans hY)

private theorem times_dim_one_entry {d X Y : PTm n} (hd1 : Γ ⊢[PRAAx] d ≐ one) :
    Γ ⊢[PRAAx] entry (times d X Y) zero ≐ multiply (entry X zero) (entry Y zero) := by
  have h0 : Γ ⊢[PRAAx] lt zero d := lt_congr (.eqRefl zero) hd1.eqSymm Order.zero_lt_one
  have h := cyclic_product_at_conv d X Y zero h0
  have hms0 : Γ ⊢[PRAAx] LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors.modSub d zero zero ≐ zero := by
    unfold LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors.modSub
    exact (rem_congr (.eqRefl _) hd1).eqTrans (rem_one_eq_zero _)
  have hcon : Γ ⊢[PRAAx]
      cyclicConvRational d zero X Y ≐
      RationalFiniteSum.sum cyclicConvRationalBody (succ zero) (pairT d (pairT zero (pairT X Y))) := by
    unfold cyclicConvRational
    ipra_congr (RationalFiniteSum.sum cyclicConvRationalBody (var 0) (pairT (var 1) (pairT zero (pairT (var 2) (var 3)))) : PTm 4)
      with [hd1, .eqRefl d, .eqRefl X, .eqRefl Y]
      using [RationalFiniteSum.subst_sum, subst_pairT]
  have hsum : Γ ⊢[PRAAx] RationalFiniteSum.sum cyclicConvRationalBody (succ zero) (pairT d (pairT zero (pairT X Y))) ≐
      add (integerCode (ZT.natLit 0)) (RationalFiniteSum.term cyclicConvRationalBody zero (pairT d (pairT zero (pairT X Y)))) :=
    (RationalFiniteSum.sum_succ cyclicConvRationalBody zero (pairT d (pairT zero (pairT X Y)))).eqTrans
      (add_congr (RationalFiniteSum.sum_zero _ _) (.eqRefl _))
  have hterm : Γ ⊢[PRAAx]
      RationalFiniteSum.term cyclicConvRationalBody zero (pairT d (pairT zero (pairT X Y))) ≐
      multiply (entry X zero) (entry Y zero) :=
    (cyclicConvRationalBody_at d zero X Y zero).eqTrans
      (multiply_congr (.eqRefl _) (entry_congr (.eqRefl Y) hms0))
  have hadd0 := (add_congr integerCode_zero_eq_natCode_zero hterm).eqTrans
    ((RationalAlgebra.add_commutative (natCode zero) _).eqTrans
      ((add_zero_right _).eqTrans (normalize_fixed_point _ (multiply_guard _ _))))
  exact h.eqTrans (hcon.eqTrans (hsum.eqTrans hadd0))

theorem cyclic_conjugate_basis_zero {d : PTm n} (_hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] cyclicConjugate d (rationalBasis d zero) ≐ rationalBasis d zero :=
  cyclic_conjugate_one d

theorem cyclic_conjugate_product_of_one_le {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (X Y : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (times d X Y) ≐
      times d (cyclicConjugate d X) (cyclicConjugate d Y) := by
  refine .orE (lt_or_le d two) ?_ ?_
  · have hd1 : (lt d two :: Γ) ⊢[PRAAx] d ≐ one := eq_one_of_le_one_lt_two hd.wk Prf.hyp0
    have h0 : (lt d two :: Γ) ⊢[PRAAx] lt zero d :=
      lt_congr (.eqRefl zero) hd1.eqSymm Order.zero_lt_one
    have hconj0 : ∀ Z : PTm n, (lt d two :: Γ) ⊢[PRAAx]
        entry (cyclicConjugate d Z) zero ≐ recode (entry Z zero) := fun Z =>
      (cyclic_conjugate_at d Z zero h0).eqTrans
        (recode_congr_local (entry_congr (.eqRefl Z) (by
          unfold LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors.modSub
          exact (rem_congr (.eqRefl _) hd1).eqTrans (rem_one_eq_zero _))))
    have hL : (lt d two :: Γ) ⊢[PRAAx] entry (cyclicConjugate d (times d X Y)) zero ≐
        multiply (entry X zero) (entry Y zero) :=
      (hconj0 (times d X Y)).eqTrans
        ((recode_congr_local (times_dim_one_entry hd1)).eqTrans
          (normalize_fixed_point _ (multiply_guard _ _)))
    have hR : (lt d two :: Γ) ⊢[PRAAx]
        entry (times d (cyclicConjugate d X) (cyclicConjugate d Y)) zero ≐
          multiply (entry X zero) (entry Y zero) :=
      (times_dim_one_entry hd1).eqTrans
        ((multiply_congr (hconj0 X) (hconj0 Y)).eqTrans
          ((multiply_recode_left (entry X zero) (recode (entry Y zero))).eqTrans
            (multiply_recode_right (entry X zero) (entry Y zero))))
    exact vec_eq_of_dim_one hd1 (reduce_cyclic_conjugate d _) (reduce_product _ d _ _)
      (hL.eqTrans hR.eqSymm)
  · exact cyclic_conjugate_product X Y Prf.hyp0

theorem dilate_basis_zero_of_one_le {d u : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Γ ⊢[PRAAx] dilate d u (rationalBasis d zero) ≐ rationalBasis d zero := by
  refine .orE (lt_or_le d two) ?_ ?_
  · have hd1 : (lt d two :: Γ) ⊢[PRAAx] d ≐ one := eq_one_of_le_one_lt_two hd.wk Prf.hyp0
    refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_bind c hc with [hd1] shifting [d, u] using [subst_dilate, subst_rationalBasis]
    have hc0 : _ ⊢[PRAAx] c ≐ zero := lt_one_eq_zero (lt_congr (.eqRefl c) hd1 hc)
    have h0 : _ ⊢[PRAAx] lt zero d' := lt_congr (.eqRefl zero) hd1.eqSymm Order.zero_lt_one
    have hrc : _ ⊢[PRAAx] rem (u' * c) d' ≐ zero :=
      (rem_congr (.eqRefl _) hd1).eqTrans (rem_one_eq_zero _)
    exact (dilate_at u' _ hc).eqTrans
      ((entry_congr (.eqRefl _) hrc).eqTrans
        ((rational_basis_at d' zero zero h0).eqTrans
          ((rational_basis_at d' zero zero h0).eqSymm.eqTrans
            (entry_congr (.eqRefl _) hc0.eqSymm))))
  · exact dilate_basis_zero Prf.hyp0 hu.wk

theorem dilate_product_of_one_le {d u : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hu : Γ ⊢[PRAAx] gcd u d ≐ one) (X Y : PTm n) :
    Γ ⊢[PRAAx] dilate d u (times d X Y) ≐ times d (dilate d u X) (dilate d u Y) := by
  refine .orE (lt_or_le d two) ?_ ?_
  · have hd1 : (lt d two :: Γ) ⊢[PRAAx] d ≐ one := eq_one_of_le_one_lt_two hd.wk Prf.hyp0
    have h0 : (lt d two :: Γ) ⊢[PRAAx] lt zero d :=
      lt_congr (.eqRefl zero) hd1.eqSymm Order.zero_lt_one
    have hdil0 : ∀ Z : PTm n, (lt d two :: Γ) ⊢[PRAAx]
        entry (dilate d u Z) zero ≐ entry Z zero := fun Z =>
      (dilate_at u Z h0).eqTrans
        (entry_congr (.eqRefl Z) ((rem_congr (.eqRefl _) hd1).eqTrans (rem_one_eq_zero _)))
    have hred0 : (lt d two :: Γ) ⊢[PRAAx] reduce d (times d X Y) ≐ times d X Y :=
      reduce_product (cyclicTensor d) d X Y
    have hred_d : (lt d two :: Γ) ⊢[PRAAx]
        dilate d u (reduce d (times d X Y)) ≐ dilate d u (times d X Y) := by
      ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl d, .eqRefl u, hred0]
        using [subst_dilate]
    have hred : (lt d two :: Γ) ⊢[PRAAx]
        reduce d (dilate d u (times d X Y)) ≐ dilate d u (times d X Y) :=
      (dilate_reduce d u (times d X Y)).eqSymm.eqTrans hred_d
    have hL := (hdil0 (times d X Y)).eqTrans (times_dim_one_entry hd1)
    have hR := (times_dim_one_entry hd1).eqTrans (multiply_congr (hdil0 X) (hdil0 Y))
    exact vec_eq_of_dim_one hd1 hred (reduce_product _ d _ _) (hL.eqTrans hR.eqSymm)
  · exact dilate_product X Y Prf.hyp0 hu.wk

theorem dilate_scale_of_one_le (d u α X : PTm n) :
    Γ ⊢[PRAAx] dilate d u (rationalScale d α X) ≐ rationalScale d α (dilate d u X) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d, u, α, X] using [subst_dilate, subst_rationalScale]
  have hd : _ ⊢[PRAAx] le one d' := le_trans (Common.one_le_succ c) hc
  have hrc : _ ⊢[PRAAx] lt (rem (u' * c) d') d' := rem_lt_of_one_le hd (u' * c)
  exact (dilate_at u' _ hc).eqTrans
    ((rational_scale_at d' α' X' _ hrc).eqTrans
      ((multiply_congr (.eqRefl α') (dilate_at u' X' hc).eqSymm).eqTrans
        (rational_scale_at d' α' (dilate d' u' X') c hc).eqSymm))

theorem cyclic_conjugate_scale_of_one_le (d α X : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (rationalScale d α X) ≐
      rationalScale d α (cyclicConjugate d X) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_bind c hc shifting [d, α, X] using [subst_cyclicConjugate, subst_rationalScale]
  have hd : _ ⊢[PRAAx] le one d' := le_trans (Common.one_le_succ c) hc
  have hms := LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors.modSub_lt (Common.pos_of_one_le hd) zero c
  exact (cyclic_conjugate_at d' _ c hc).eqTrans
    ((recode_congr_local (rational_scale_at d' α' X' _ hms)).eqTrans
      ((normalize_fixed_point _ (multiply_guard α' _)).eqTrans
        ((multiply_recode_right α' _).eqSymm.eqTrans
          ((multiply_congr (.eqRefl α') (cyclic_conjugate_at d' X' c hc).eqSymm).eqTrans
            (rational_scale_at d' α' (cyclicConjugate d' X') c hc).eqSymm))))

theorem cyclic_conjugate_zero (d : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (rationalZero d) ≐ rationalZero d := by
  refine (cyclic_conjugate_dilate d (rationalZero d)).eqTrans ?_
  have h := dilate_zero (Γ := Γ) d (monus d one)
  exact (reduce_congr h).eqTrans (reduce_zero d)

theorem cyclic_conjugate_add (d X Y : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (rationalAdd d X Y) ≐
      rationalAdd d (cyclicConjugate d X) (cyclicConjugate d Y) := by
  refine (cyclic_conjugate_dilate d (rationalAdd d X Y)).eqTrans ?_
  have h1 := reduce_congr (d := d) (dilate_add (Γ := Γ) d (monus d one) X Y)
  have h2 : Γ ⊢[PRAAx] reduce d (rationalAdd d (dilate d (monus d one) X) (dilate d (monus d one) Y)) ≐
      rationalAdd d (reduce d (dilate d (monus d one) X)) (reduce d (dilate d (monus d one) Y)) :=
    of_exact Γ d (reduce_twice d _) (reduce_add d _ _) (by
      rw [of_reduce, of_add, of_add, of_reduce, of_reduce])
  exact h1.eqTrans (h2.eqTrans
    (rationalAdd_congr (.eqRefl d)
      (cyclic_conjugate_dilate d X).eqSymm
      (cyclic_conjugate_dilate d Y).eqSymm))

/-! ## Section 2 — Bounded cyclic vector sums (`rationalVectorSum`) -/

/-- Coordinate-extraction body for `rationalVectorSum_at`. -/
def vecEntryBody (f : PTm 2) : PTm 2 :=
  entry (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

private theorem vecEntryBody_at (f : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (vecEntryBody f) i (pairT c x) ≐ entry (inst2 f i x) c := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT c x] (entry (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))) ≐ _
  rw [subst_entry, subst_inst2]
  simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (congrInst2 f (.eqRefl i) (snd_pair c x)) (fst_pair c x)

theorem rationalVectorSum_at (f : PTm 2) {d N x c : PTm n} (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] entry (rationalVectorSum f d N x) c ≐
      RationalFiniteSum.sum (vecEntryBody f) N (pairT c x) := by
  ipra_induct N using [subst_entry, subst_rationalVectorSum, RationalFiniteSum.subst_sum, subst_pairT]
  · exact (entry_congr (rational_vector_sum_zero f d x) (.eqRefl c)).eqTrans
      ((rational_zero_at d c hc).eqTrans
        (integerCode_zero_eq_natCode_zero.eqSymm.eqTrans (RationalFiniteSum.sum_zero _ _).eqSymm))
  · ipra_scope k sh Δ shifting [d, x, c]
    have hc' : Δ ⊢[PRAAx] lt c' d' := by
      simpa only [c', d', sh, Fm.shift, shift_eq_subst, subst_lt] using (Prf.shift hc).wk
    have hstep := rational_vector_sum_succ (Γ := Δ) f d' k x'
    have hih : Δ ⊢[PRAAx] entry (rationalVectorSum f d' k x') c' ≐
        RationalFiniteSum.sum (vecEntryBody f) k (pairT c' x') := by
      simpa only [Δ, d', c', x', k, sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    simpa only [Δ, d', c', x', k, sh, shift_eq_subst, subst_pairT] using
      (entry_congr hstep (.eqRefl c')).eqTrans
        ((rational_add_at d' _ _ c' hc').eqTrans
          ((add_congr hih (vecEntryBody_at f k c' x').eqSymm).eqTrans
            (RationalFiniteSum.sum_succ (vecEntryBody f) k (pairT c' x')).eqSymm))


theorem rationalVectorSum_eq_of_entries (f g : PTm 2) (d N M x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      entry (rationalVectorSum f (Syn.shift d) (Syn.shift N) (Syn.shift x)) (var 0) ≐
        entry (rationalVectorSum g (Syn.shift d) (Syn.shift M) (Syn.shift y)) (var 0))) :
    Γ ⊢[PRAAx] rationalVectorSum f d N x ≐ rationalVectorSum g d M y := by
  refine (reduce_vectorSum f d N x).eqSymm.eqTrans (Prf.eqTrans ?_ (reduce_vectorSum g d M y))
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody, _, rfl⟩ ⟨vectorBody, _, rfl⟩ ?_
  ipra_bind c hc with [h] shifting [d, N, M, x, y]
    using [subst_reduce, subst_rationalVectorSum]
  have hpt : (lt c d' :: List.map Fm.shift Γ) ⊢[PRAAx] entry (rationalVectorSum f d' N' x') c ≐
      entry (rationalVectorSum g d' M' y') c := by
    have h' := Prf.allE c h
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_rationalVectorSum,
      Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_2] at h'
    exact h'.impE hc
  exact (reduce_at _ hc).eqTrans ((recode_congr_local hpt).eqTrans (reduce_at _ hc).eqSymm)

theorem rationalVectorSum_congr (f g : PTm 2) {d N x y : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      reduce (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) ≐
        reduce (Syn.shift d) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] rationalVectorSum f d N x ≐ rationalVectorSum g d N y := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k N ⟶
      rationalVectorSum f d k x ≐ rationalVectorSum g d k y := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_rationalVectorSum]
    · exact .impI ((rational_vector_sum_zero f d x).eqTrans (rational_vector_sum_zero g d y).eqSymm)
    · ipra_step [ih] with [h] using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_rationalVectorSum]
      ipra_scope j sh Δ0 shifting [d, N, x, y]
      refine .impI ?_
      let Δ := le (succ j) N' :: Δ0
      have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] rationalVectorSum f d' j x' ≐ rationalVectorSum g d' j y' :=
        ih.wk.impE (le_of_lt hj)
      have hpt : Δ ⊢[PRAAx] reduce d' (inst2 f j x') ≐ reduce d' (inst2 g j y') := by
        have h' := Prf.allE j (h.wk (ψ := le (succ j) N'))
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_reduce, subst_inst2,
          Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_2] at h'
        exact h'.impE (by simpa only [Δ, Δ0, N', shift_eq_subst] using hj)
      refine of_exact Δ d' (reduce_vectorSum f d' (succ j) x') (reduce_vectorSum g d' (succ j) y') ?_
      simp only [← shift_eq_subst] at hih hpt ⊢
      rw [of_congr Δ d' (rational_vector_sum_succ f d' j x'),
          of_congr Δ d' (rational_vector_sum_succ g d' j y'),
          of_add, of_add, of_congr Δ d' hih, (of_eq Δ d').mpr hpt]
  exact (hupto N).impE (le_refl N)

theorem rationalVectorSum_zero_of_all_zero (f : PTm 2) {d N x : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      reduce (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) ≐ rationalZero (Syn.shift d))) :
    Γ ⊢[PRAAx] rationalVectorSum f d N x ≐ rationalZero d := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k N ⟶
      rationalVectorSum f d k x ≐ rationalZero d := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_rationalVectorSum, subst_rationalZero]
    · exact .impI (rational_vector_sum_zero f d x)
    · ipra_step [ih] with [h]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_rationalVectorSum, subst_rationalZero]
      ipra_scope j sh Δ0 shifting [d, N, x]
      refine .impI ?_
      let Δ := le (succ j) N' :: Δ0
      have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] rationalVectorSum f d' j x' ≐ rationalZero d' :=
        ih.wk.impE (le_of_lt hj)
      have hpt : Δ ⊢[PRAAx] reduce d' (inst2 f j x') ≐ rationalZero d' := by
        have h' := Prf.allE j (h.wk (ψ := le (succ j) N'))
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_reduce, subst_inst2,
          subst_rationalZero, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_2] at h'
        exact h'.impE (by simpa only [Δ, Δ0, N', shift_eq_subst] using hj)
      refine of_exact Δ d' (reduce_vectorSum f d' (succ j) x') (reduce_zero d') ?_
      simp only [← shift_eq_subst] at hih hpt ⊢
      rw [of_congr Δ d' (rational_vector_sum_succ f d' j x'), of_add,
          of_congr Δ d' hih, (of_eq Δ d').mpr (hpt.eqTrans (reduce_zero d').eqSymm),
          of_zero]
      ring
  exact (hupto N).impE (le_refl N)

def constVecBody : PTm 2 := var 1

theorem rationalVectorSum_const (d N V : PTm n) :
    Γ ⊢[PRAAx] rationalVectorSum constVecBody d N V ≐ rationalScale d (natCode N) V := by
  ipra_induct N using [subst_rationalVectorSum, subst_rationalScale, subst_natCode]
  · exact (rational_vector_sum_zero constVecBody d V).eqTrans (rationalScale_zero_vec d V).eqSymm
  · ipra_scope k sh Δ shifting [d, V]
    have hV : inst2 constVecBody k V' = V' := by simp [constVecBody, inst2]
    have hsucc_nat : Δ ⊢[PRAAx] natCode (succ k) ≐ add (natCode k) (natCode one) :=
      (natCode_congr ((add_succ k zero).eqTrans (congrSucc (add_zero k))).eqSymm).eqTrans (natCode_add k one).eqSymm
    have hRHS : Δ ⊢[PRAAx] rationalScale d' (natCode (succ k)) V' ≐
        rationalAdd d' (rationalScale d' (natCode k) V') (reduce d' V') := by
      have h1 : Δ ⊢[PRAAx] rationalScale d' (natCode (succ k)) V' ≐
          rationalAdd d' (rationalScale d' (natCode k) V') (rationalScale d' (natCode one) V') :=
        (rationalScale_congr (.eqRefl d') hsucc_nat (.eqRefl V')).eqTrans
          (rationalScale_add_scalar d' (natCode k) (natCode one) V')
      refine h1.eqTrans (rationalAdd_congr (.eqRefl d') (.eqRefl _) ?_)
      refine packed_vectors_eq_of_entries d' _ _ ⟨_, _, rfl⟩ ⟨vectorBody, _, rfl⟩ ?_
      ipra_bind c hc shifting [d', V'] using [subst_rationalScale, subst_natCode, subst_reduce]
      exact (rational_scale_at d'' (natCode one) V'' c hc).eqTrans
        ((multiply_one_left (entry V'' c)).eqTrans (reduce_at V'' hc).eqSymm)
    refine of_exact Δ d' (reduce_vectorSum constVecBody d' (succ k) V') (reduce_scale d' _ V') ?_
    dsimp only [d', k, V'] at hRHS ⊢
    rw [of_congr Δ _ (rational_vector_sum_succ constVecBody _ _ _), hV,
        of_add, of_congr Δ _ Prf.hyp0, of_congr Δ _ hRHS, of_add, of_reduce]

def shiftVecBody (f : PTm 2) : PTm 2 := inst2 f (fstT (var 1) + var 0) (sndT (var 1))

private theorem shiftVecBody_at (f : PTm 2) (a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftVecBody f) b (pairT a x) ≐ inst2 f (a + b) x := by
  change Γ ⊢[PRAAx] Syn.subst ![b, pairT a x] (inst2 f (fstT (var 1) + var 0) (sndT (var 1))) ≐ _
  rw [subst_inst2]
  simp only [PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (congrAdd (fst_pair a x) (.eqRefl b)) (snd_pair a x)

theorem rationalVectorSum_split_at (f : PTm 2) (d a b x : PTm n) :
    Γ ⊢[PRAAx] rationalVectorSum f d (a + b) x ≐
      rationalAdd d (rationalVectorSum f d a x) (rationalVectorSum (shiftVecBody f) d b (pairT a x)) := by
  ipra_induct b using [subst_rationalVectorSum, subst_rationalAdd, subst_pairT, PTm.subst_add]
  · have hz : Γ ⊢[PRAAx] rationalVectorSum f d (a + zero) x ≐ rationalVectorSum f d a x := by
      ipra_rw [add_zero] using [subst_rationalVectorSum]
    refine of_exact Γ d (reduce_vectorSum f d (a + zero) x) (reduce_add d _ _) ?_
    rw [of_congr Γ d hz, of_add, of_congr Γ d (rational_vector_sum_zero _ d _), of_zero]
    ring
  · ipra_scope k sh Δ shifting [d, a, x]
    have hlhs : Δ ⊢[PRAAx] rationalVectorSum f d' (a' + succ k) x' ≐
        rationalAdd d' (rationalVectorSum f d' (a' + k) x') (inst2 f (a' + k) x') :=
      (by ipra_rw [add_succ] using [subst_rationalVectorSum] :
          Δ ⊢[PRAAx] rationalVectorSum f d' (a' + succ k) x' ≐ rationalVectorSum f d' (succ (a' + k)) x').eqTrans
        (rational_vector_sum_succ f d' (a' + k) x')
    refine of_exact Δ d' (reduce_vectorSum f d' (a' + succ k) x') (reduce_add d' _ _) ?_
    have hih : Δ ⊢[PRAAx] rationalVectorSum f d' (a' + k) x' ≐
        rationalAdd d' (rationalVectorSum f d' a' x') (rationalVectorSum (shiftVecBody f) d' k (pairT a' x')) := by
      simpa only [Δ, d', a', k, x', sh, shift_eq_subst, subst_pairT, PTm.subst_add, subst_rationalVectorSum] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have hrhs : Δ ⊢[PRAAx] rationalVectorSum (shiftVecBody f) d' (succ k) (pairT a' x') ≐
        rationalAdd d' (rationalVectorSum (shiftVecBody f) d' k (pairT a' x')) (inst2 f (a' + k) x') :=
      (rational_vector_sum_succ (shiftVecBody f) d' k (pairT a' x')).eqTrans
        (rationalAdd_congr (.eqRefl d') (.eqRefl _) (shiftVecBody_at f a' k x'))
    simpa only [Δ, d', a', k, x', sh, shift_eq_subst, subst_pairT, PTm.subst_add, subst_rationalVectorSum] using (by
      rw [of_congr Δ d' hlhs, of_add, of_congr Δ d' hih, of_add,
          of_add, of_congr Δ d' hrhs, of_add]
      ring
      : ofVector Δ d' (rationalVectorSum f d' (a' + succ k) x') =
        ofVector Δ d' (rationalAdd d' (rationalVectorSum f d' a' x') (rationalVectorSum (shiftVecBody f) d' (succ k) (pairT a' x'))))

def scaleVecBody (f : PTm 2) : PTm 2 :=
  rationalScale (fstT (fstT (var 1))) (sndT (fstT (var 1))) (inst2 f (var 0) (sndT (var 1)))

private theorem scaleVecBody_at (f : PTm 2) (d α k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaleVecBody f) k (pairT (pairT d α) x) ≐
      rationalScale d α (inst2 f k x) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT (pairT d α) x] (scaleVecBody f) ≐ _
  simp only [scaleVecBody, subst_rationalScale, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact rationalScale_congr
    ((fst_congr (fst_pair _ _)).eqTrans (fst_pair d α))
    ((snd_congr (fst_pair _ _)).eqTrans (snd_pair d α))
    (congrInst2 f (.eqRefl k) (snd_pair _ _))

theorem rationalVectorSum_scale (f : PTm 2) (d α N x : PTm n) :
    Γ ⊢[PRAAx] rationalScale d α (rationalVectorSum f d N x) ≐
      rationalVectorSum (scaleVecBody f) d N (pairT (pairT d α) x) := by
  ipra_induct N using [subst_rationalScale, subst_rationalVectorSum, subst_pairT]
  · have hsz : Γ ⊢[PRAAx] rationalScale d α (rationalZero d) ≐ rationalZero d := by
      refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
      ipra_bind c hc shifting [d, α] using [subst_rationalScale, subst_rationalZero]
      exact (rational_scale_at d' α' _ c hc).eqTrans
        ((multiply_congr (.eqRefl α') (rational_zero_at d' c hc)).eqTrans
          ((multiply_zero_right α').eqTrans (rational_zero_at d' c hc).eqSymm))
    exact (rationalScale_congr (.eqRefl d) (.eqRefl α) (rational_vector_sum_zero f d x)).eqTrans
      (hsz.eqTrans (rational_vector_sum_zero _ d _).eqSymm)
  · ipra_scope k sh Δ shifting [d, α, x]
    have hdist : ∀ A B : PTm (n + 1), Δ ⊢[PRAAx]
        rationalScale d' α' (rationalAdd d' A B) ≐
          rationalAdd d' (rationalScale d' α' A) (rationalScale d' α' B) := fun A B => by
      refine packed_vectors_eq_of_entries d' _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
      ipra_bind c hc shifting [d', α', A, B] using [subst_rationalScale, subst_rationalAdd]
      exact (rational_scale_at d'' α'' _ c hc).eqTrans
        ((multiply_congr (.eqRefl α'') (rational_add_at d'' A' B' c hc)).eqTrans
          ((multiply_add α'' (entry A' c) (entry B' c)).eqTrans
            ((add_congr (rational_scale_at d'' α'' A' c hc).eqSymm
                        (rational_scale_at d'' α'' B' c hc).eqSymm).eqTrans
              (rational_add_at d'' _ _ c hc).eqSymm)))
    refine of_exact Δ d' (reduce_scale d' α' _) (reduce_vectorSum (scaleVecBody f) d' (succ k) _) ?_
    have hih : Δ ⊢[PRAAx] rationalScale d' α' (rationalVectorSum f d' k x') ≐
        rationalVectorSum (scaleVecBody f) d' k (pairT (pairT d' α') x') := by
      simpa only [Δ, d', α', k, x', sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    simpa only [Δ, d', α', k, x', sh, shift_eq_subst, subst_pairT] using (by
      rw [of_congr Δ d' (rationalScale_congr (.eqRefl d') (.eqRefl α') (rational_vector_sum_succ f d' k x')),
          of_congr Δ d' (hdist _ _), of_add, of_congr Δ d' hih,
          of_congr Δ d' (rational_vector_sum_succ (scaleVecBody f) d' k (pairT (pairT d' α') x')),
          of_add, of_congr Δ d' (scaleVecBody_at f d' α' k x')]
      : ofVector Δ d' (rationalScale d' α' (rationalVectorSum f d' (succ k) x')) =
        ofVector Δ d' (rationalVectorSum (scaleVecBody f) d' (succ k) (pairT (pairT d' α') x')))

def mulLeftVecBody (f : PTm 2) : PTm 2 :=
  times (fstT (fstT (var 1))) (sndT (fstT (var 1))) (inst2 f (var 0) (sndT (var 1)))

private theorem mulLeftVecBody_at (f : PTm 2) (d V k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mulLeftVecBody f) k (pairT (pairT d V) x) ≐
      times d V (inst2 f k x) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT (pairT d V) x] (mulLeftVecBody f) ≐ _
  simp only [mulLeftVecBody, subst_times, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact times_congr
    ((fst_congr (fst_pair _ _)).eqTrans (fst_pair d V))
    ((snd_congr (fst_pair _ _)).eqTrans (snd_pair d V))
    (congrInst2 f (.eqRefl k) (snd_pair _ _))

theorem rationalVectorSum_mul_left (f : PTm 2) (d V N x : PTm n) :
    Γ ⊢[PRAAx] times d V (rationalVectorSum f d N x) ≐
      rationalVectorSum (mulLeftVecBody f) d N (pairT (pairT d V) x) := by
  ipra_induct N using [subst_times, subst_rationalVectorSum, subst_pairT]
  · refine of_exact Γ d (reduce_product _ d _ _) (reduce_vectorSum _ d zero _) ?_
    rw [of_congr Γ d (times_congr (.eqRefl d) (.eqRefl V) (rational_vector_sum_zero f d x)),
        of_times, of_zero,
        of_congr Γ d (rational_vector_sum_zero _ d _), of_zero]
    ring
  · ipra_scope k sh Δ shifting [d, V, x]
    refine of_exact Δ d' (reduce_product _ d' _ _) (reduce_vectorSum _ d' (succ k) _) ?_
    have hih : Δ ⊢[PRAAx] times d' V' (rationalVectorSum f d' k x') ≐
        rationalVectorSum (mulLeftVecBody f) d' k (pairT (pairT d' V') x') := by
      simpa only [Δ, d', V', k, x', sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    simpa only [Δ, d', V', k, x', sh, shift_eq_subst, subst_pairT] using (by
      rw [of_congr Δ d' (times_congr (.eqRefl d') (.eqRefl V') (rational_vector_sum_succ f d' k x')),
          of_times, of_add,
          of_congr Δ d' (rational_vector_sum_succ (mulLeftVecBody f) d' k (pairT (pairT d' V') x')),
          of_add, of_congr Δ d' (mulLeftVecBody_at f d' V' k x'), of_times,
          ← of_congr Δ d' hih, of_times]
      ring
      : ofVector Δ d' (times d' V' (rationalVectorSum f d' (succ k) x')) =
        ofVector Δ d' (rationalVectorSum (mulLeftVecBody f) d' (succ k) (pairT (pairT d' V') x')))

def mulRightVecBody (f : PTm 2) : PTm 2 :=
  times (fstT (fstT (var 1))) (inst2 f (var 0) (sndT (var 1))) (sndT (fstT (var 1)))

private theorem mulRightVecBody_at (f : PTm 2) (d V k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mulRightVecBody f) k (pairT (pairT d V) x) ≐
      times d (inst2 f k x) V := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT (pairT d V) x] (mulRightVecBody f) ≐ _
  simp only [mulRightVecBody, subst_times, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact times_congr
    ((fst_congr (fst_pair _ _)).eqTrans (fst_pair d V))
    (congrInst2 f (.eqRefl k) (snd_pair _ _))
    ((snd_congr (fst_pair _ _)).eqTrans (snd_pair d V))

theorem rationalVectorSum_mul_right (f : PTm 2) (d V N x : PTm n) :
    Γ ⊢[PRAAx] times d (rationalVectorSum f d N x) V ≐
      rationalVectorSum (mulRightVecBody f) d N (pairT (pairT d V) x) := by
  refine (cyclic_product_comm d _ V).eqTrans ((rationalVectorSum_mul_left f d V N x).eqTrans ?_)
  refine rationalVectorSum_congr (mulLeftVecBody f) (mulRightVecBody f) ?_
  ipra_enter [_hk] using [subst_lt, subst_reduce, subst_inst2, subst_pairT]
  exact reduce_congr
    ((mulLeftVecBody_at f _ _ _ _).eqTrans
      ((cyclic_product_comm _ _ _).eqTrans (mulRightVecBody_at f _ _ _ _).eqSymm))

/-! ### Fubini, reindexing, filtered bijections, grid product, and linear operators -/

def rowVecInner (a : PTm 3) : PTm 2 :=
  Syn.subst ![fstT (var 1), var 0, sndT (var 1)] a

def colVecInner (a : PTm 3) : PTm 2 :=
  Syn.subst ![var 0, fstT (var 1), sndT (var 1)] a

def rowVecSumBody (a : PTm 3) : PTm 2 :=
  rationalVectorSum (rowVecInner a) (fstT (var 1)) (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

def colVecSumBody (a : PTm 3) : PTm 2 :=
  rationalVectorSum (colVecInner a) (fstT (var 1)) (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

private theorem rowVecSumBody_at (a : PTm 3) (d i M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowVecSumBody a) i (pairT d (pairT M x)) ≐
      rationalVectorSum (rowVecInner a) d M (pairT i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT d (pairT M x)] (rowVecSumBody a) ≐ _
  simp only [rowVecSumBody, subst_rationalVectorSum, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rationalVectorSum (rowVecInner a) (var 0) (var 1) (pairT (var 2) (var 3)) : PTm 4)
    with [fst_pair d (pairT M x), (fst_congr (snd_pair d (pairT M x))).eqTrans (fst_pair M x),
          .eqRefl i, (snd_congr (snd_pair d (pairT M x))).eqTrans (snd_pair M x)]
    using [subst_rationalVectorSum, subst_pairT]

private theorem colVecSumBody_at (a : PTm 3) (d j N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colVecSumBody a) j (pairT d (pairT N x)) ≐
      rationalVectorSum (colVecInner a) d N (pairT j x) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT d (pairT N x)] (colVecSumBody a) ≐ _
  simp only [colVecSumBody, subst_rationalVectorSum, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rationalVectorSum (colVecInner a) (var 0) (var 1) (pairT (var 2) (var 3)) : PTm 4)
    with [fst_pair d (pairT N x), (fst_congr (snd_pair d (pairT N x))).eqTrans (fst_pair N x),
          .eqRefl j, (snd_congr (snd_pair d (pairT N x))).eqTrans (snd_pair N x)]
    using [subst_rationalVectorSum, subst_pairT]

private theorem eqCongrSubst (a : PTm 3) {u0 v0 u1 v1 u2 v2 : PTm n}
    (h0 : Γ ⊢[PRAAx] u0 ≐ v0) (h1 : Γ ⊢[PRAAx] u1 ≐ v1) (h2 : Γ ⊢[PRAAx] u2 ≐ v2) :
    Γ ⊢[PRAAx] Syn.subst ![u0, u1, u2] a ≐ Syn.subst ![v0, v1, v2] a := by
  let ps : Fin 3 → EqPair Γ := ![⟨u0, v0, h0⟩, ⟨u1, v1, h1⟩, ⟨u2, v2, h2⟩]
  have h := eqCongrPairs a ps
  have hl : (fun i : Fin 3 => (ps i).lhs) = ![u0, u1, u2] := by funext i; fin_cases i <;> rfl
  have hr : (fun i : Fin 3 => (ps i).rhs) = ![v0, v1, v2] := by funext i; fin_cases i <;> rfl
  rwa [hl, hr] at h

private theorem sum_congr_bounded (A B : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐ inst2 B (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum A N x ≐ RationalFiniteSum.sum B N y := by
  refine RationalFiniteSum.sum_ext A B N x y ?_
  unfold RationalFiniteSum.termwiseEq
  refine .allI (.impI ?_)
  exact rationalEq_of_eq (Prf.impE h.allOpen.wk Prf.hyp0)

theorem rationalVectorSum_fubini (a : PTm 3) (d N M x : PTm n) :
    Γ ⊢[PRAAx]
      rationalVectorSum (rowVecSumBody a) d N (pairT d (pairT M x)) ≐
        rationalVectorSum (colVecSumBody a) d M (pairT d (pairT N x)) := by
  refine rationalVectorSum_eq_of_entries _ _ d N M _ _ ?_
  ipra_bind c hc shifting [d, N, M, x] using [subst_entry, subst_rationalVectorSum, subst_pairT]
  let aEntry : PTm 3 := entry (Syn.subst ![var 0, var 1, sndT (var 2)] a) (fstT (var 2))
  have hrow : (lt c d' :: List.map Fm.shift Γ) ⊢[PRAAx] entry (rationalVectorSum (rowVecSumBody a) d' N' (pairT d' (pairT M' x'))) c ≐
      RationalFiniteFubini.rowFirst aEntry N' M' (pairT c x') := by
    have hc' : (lt c d' :: List.map Fm.shift Γ) ⊢[PRAAx] lt c d' := hc
    refine (rationalVectorSum_at (rowVecSumBody a) hc').eqTrans ?_
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [hc] using [subst_lt, subst_pairT]
    have h1 := vecEntryBody_at (Γ := lt (var 0) (Syn.shift N') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)) (rowVecSumBody a) (var 0) (Syn.shift c) (pairT (Syn.shift d') (pairT (Syn.shift M') (Syn.shift x')))
    have h2 := entry_congr (rowVecSumBody_at (Γ := lt (var 0) (Syn.shift N') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)) a (Syn.shift d') (var 0) (Syn.shift M') (Syn.shift x')) (.eqRefl (Syn.shift c))
    have h3 := rationalVectorSum_at (rowVecInner a) (N := Syn.shift M') (x := pairT (var 0) (Syn.shift x')) hc
    have h4 : (lt (var 0) (Syn.shift N') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)) ⊢[PRAAx]
        RationalFiniteSum.sum (vecEntryBody (rowVecInner a)) (Syn.shift M') (pairT (Syn.shift c) (pairT (var 0) (Syn.shift x'))) ≐
        RationalFiniteFubini.row aEntry (var 0) (Syn.shift M') (pairT (Syn.shift c) (Syn.shift x')) := by
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [_hj] using [subst_lt, subst_pairT]
      have hs1 := vecEntryBody_at (Γ := lt (var 0) (Syn.shift (Syn.shift M')) :: List.map Fm.shift (lt (var 0) (Syn.shift N') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ))) (rowVecInner a) (var 0) (Syn.shift (Syn.shift c)) (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x')))
      let Δ3 := lt (var 0) (Syn.shift (Syn.shift M')) :: List.map Fm.shift (lt (var 0) (Syn.shift N') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ))
      have hs2 : Δ3 ⊢[PRAAx]
          inst2 (rowVecInner a) (var 0) (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))) ≐
          Syn.subst ![Syn.shift (var 0), var 0, Syn.shift (Syn.shift x')] a := by
        have hf := fst_pair (Γ := Δ3) (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))
        have hs := snd_pair (Γ := Δ3) (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))
        have hcomp : inst2 (rowVecInner a) (var 0) (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))) =
            Syn.subst ![fstT (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))), var 0,
              sndT (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x')))] a := by
          simp only [inst2, rowVecInner, Syn.subst_subst]
          congr 1; funext i; fin_cases i <;> simp [subst_fstT, subst_sndT]
        rw [hcomp]
        exact eqCongrSubst a hf (.eqRefl (var 0)) hs
      have hs3 : Δ3 ⊢[PRAAx]
          inst2 (Analysis.GaussianRationalFubini.rowBody aEntry) (var 0) (pairT (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))) ≐
          entry (Syn.subst ![Syn.shift (var 0), var 0, Syn.shift (Syn.shift x')] a) (Syn.shift (Syn.shift c)) := by
        let q := pairT (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))
        have hcomp : inst2 (Analysis.GaussianRationalFubini.rowBody aEntry) (var 0) q =
            entry (Syn.subst ![fstT q, var 0, sndT (sndT q)] a) (fstT (sndT q)) := by
          simp only [inst2, Analysis.GaussianRationalFubini.rowBody, aEntry, Syn.subst_subst, subst_entry]
          exact congrArg₂ entry
            (by congr 1; funext i; fin_cases i <;> simp [subst_fstT, subst_sndT])
            (by simp [subst_fstT, subst_sndT])
        rw [hcomp]
        have hf1 := fst_pair (Γ := Δ3) (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))
        have hs1' := snd_pair (Γ := Δ3) (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))
        have hf2 := (fst_congr hs1').eqTrans (fst_pair _ _)
        have hs2' := (snd_congr hs1').eqTrans (snd_pair _ _)
        exact entry_congr (eqCongrSubst a hf1 (.eqRefl (var 0)) hs2') hf2
      have hs_eq := hs1.eqTrans ((entry_congr hs2 (.eqRefl _)).eqTrans hs3.eqSymm)
      simp only [inst2, Analysis.GaussianRationalFubini.rowBody, inst3,
        Syn.subst_subst, shift_eq_subst, Fm.shift, subst_lt, Syn.subst_var,
        List.map_cons, List.map_map, Fin.succ_zero_eq_one] at hs_eq ⊢
      have harg : (fun i : Fin 3 =>
          Syn.subst ![var 0, pairT (var 1) (pairT (Syn.subst (fun i => var i.succ.succ) c) (Syn.subst (fun i => var i.succ.succ) x'))]
            (![fstT (var 1), var 0, sndT (var 1)] i)) =
          ![fstT (pairT (var 1) (pairT (Syn.subst (fun i => var i.succ.succ) c) (Syn.subst (fun i => var i.succ.succ) x'))),
            var 0,
            sndT (pairT (var 1) (pairT (Syn.subst (fun i => var i.succ.succ) c) (Syn.subst (fun i => var i.succ.succ) x')))] := by
        funext i; fin_cases i <;> simp [subst_fstT, subst_sndT]
      rwa [harg] at hs_eq
    have h5 := (RationalFiniteFubini.row_sum_at (Γ := lt (var 0) (Syn.shift N') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)) aEntry (var 0) (Syn.shift M') (pairT (Syn.shift c) (Syn.shift x'))).eqSymm
    simp only [c, d', shift_eq_subst, Fm.shift, subst_lt, Syn.subst_var,
      List.map_cons, List.map_map, Fin.succ_zero_eq_one] at h1 h2 h3 h4 h5 ⊢
    exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5)))
  have hcol : (lt c d' :: List.map Fm.shift Γ) ⊢[PRAAx] entry (rationalVectorSum (colVecSumBody a) d' M' (pairT d' (pairT N' x'))) c ≐
      RationalFiniteFubini.columnFirst aEntry N' M' (pairT c x') := by
    have hc' : (lt c d' :: List.map Fm.shift Γ) ⊢[PRAAx] lt c d' := hc
    refine (rationalVectorSum_at (colVecSumBody a) hc').eqTrans ?_
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] with [hc] using [subst_lt, subst_pairT]
    let Δ2 := lt (var 0) (Syn.shift M') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)
    have h1 := vecEntryBody_at (Γ := Δ2) (colVecSumBody a) (var 0) (Syn.shift c) (pairT (Syn.shift d') (pairT (Syn.shift N') (Syn.shift x')))
    have h2 := entry_congr (colVecSumBody_at (Γ := Δ2) a (Syn.shift d') (var 0) (Syn.shift N') (Syn.shift x')) (.eqRefl (Syn.shift c))
    have h3 := rationalVectorSum_at (colVecInner a) (N := Syn.shift N') (x := pairT (var 0) (Syn.shift x')) hc
    have h4 : (lt (var 0) (Syn.shift M') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)) ⊢[PRAAx]
        RationalFiniteSum.sum (vecEntryBody (colVecInner a)) (Syn.shift N') (pairT (Syn.shift c) (pairT (var 0) (Syn.shift x'))) ≐
        RationalFiniteFubini.column aEntry (var 0) (Syn.shift N') (pairT (Syn.shift c) (Syn.shift x')) := by
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [_hi] using [subst_lt, subst_pairT]
      let Δ3 := lt (var 0) (Syn.shift (Syn.shift N')) :: List.map Fm.shift (lt (var 0) (Syn.shift M') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ))
      have hs1 := vecEntryBody_at (Γ := Δ3) (colVecInner a) (var 0) (Syn.shift (Syn.shift c)) (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x')))
      have hs2 : Δ3 ⊢[PRAAx]
          inst2 (colVecInner a) (var 0) (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))) ≐
          Syn.subst ![var 0, Syn.shift (var 0), Syn.shift (Syn.shift x')] a := by
        have hf := fst_pair (Γ := Δ3) (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))
        have hs := snd_pair (Γ := Δ3) (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))
        have hcomp : inst2 (colVecInner a) (var 0) (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))) =
            Syn.subst ![var 0, fstT (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x'))),
              sndT (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x')))] a := by
          simp only [inst2, colVecInner, Syn.subst_subst]
          congr 1; funext i; fin_cases i <;> simp [subst_fstT, subst_sndT]
        rw [hcomp]
        exact eqCongrSubst a (.eqRefl (var 0)) hf hs
      have hs3 : Δ3 ⊢[PRAAx]
          inst2 (Analysis.GaussianRationalFubini.columnBody aEntry) (var 0) (pairT (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))) ≐
          entry (Syn.subst ![var 0, Syn.shift (var 0), Syn.shift (Syn.shift x')] a) (Syn.shift (Syn.shift c)) := by
        let q := pairT (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))
        have hcomp : inst2 (Analysis.GaussianRationalFubini.columnBody aEntry) (var 0) q =
            entry (Syn.subst ![var 0, fstT q, sndT (sndT q)] a) (fstT (sndT q)) := by
          simp only [inst2, Analysis.GaussianRationalFubini.columnBody, aEntry, Syn.subst_subst, subst_entry]
          exact congrArg₂ entry
            (by congr 1; funext i; fin_cases i <;> simp [subst_fstT, subst_sndT])
            (by simp [subst_fstT, subst_sndT])
        rw [hcomp]
        have hf1 := fst_pair (Γ := Δ3) (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))
        have hs1' := snd_pair (Γ := Δ3) (Syn.shift (var 0)) (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x')))
        have hf2 := (fst_congr hs1').eqTrans (fst_pair _ _)
        have hs2' := (snd_congr hs1').eqTrans (snd_pair _ _)
        exact entry_congr (eqCongrSubst a (.eqRefl (var 0)) hf1 hs2') hf2
      have hs_eq := hs1.eqTrans ((entry_congr hs2 (.eqRefl _)).eqTrans hs3.eqSymm)
      simp only [Δ3, inst2, Analysis.GaussianRationalFubini.columnBody, inst3,
        Syn.subst_subst, shift_eq_subst, Fm.shift, subst_lt, Syn.subst_var,
        List.map_cons, List.map_map, Fin.succ_zero_eq_one] at hs_eq ⊢
      have harg : (fun i : Fin 3 =>
          Syn.subst ![var 0, pairT (var 1) (pairT (Syn.subst (fun i => var i.succ.succ) c) (Syn.subst (fun i => var i.succ.succ) x'))]
            (![var 0, fstT (var 1), sndT (var 1)] i)) =
          ![var 0,
            fstT (pairT (var 1) (pairT (Syn.subst (fun i => var i.succ.succ) c) (Syn.subst (fun i => var i.succ.succ) x'))),
            sndT (pairT (var 1) (pairT (Syn.subst (fun i => var i.succ.succ) c) (Syn.subst (fun i => var i.succ.succ) x')))] := by
        funext i; fin_cases i <;> simp [subst_fstT, subst_sndT]
      rwa [harg] at hs_eq
    have h5 := (RationalFiniteFubini.column_sum_at (Γ := lt (var 0) (Syn.shift M') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)) aEntry (var 0) (Syn.shift N') (pairT (Syn.shift c) (Syn.shift x'))).eqSymm
    simp only [Δ2, c, d', shift_eq_subst, Fm.shift, subst_lt, Syn.subst_var,
      List.map_cons, List.map_map, Fin.succ_zero_eq_one] at h1 h2 h3 h4 h5 ⊢
    exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5)))
  exact hrow.eqTrans ((RationalFiniteFubini.fubini aEntry N' M' (pairT c x')).eqTrans hcol.eqSymm)

private def recodeVecEntryBody (f : PTm 2) : PTm 2 :=
  recode (vecEntryBody f)

private theorem recodeVecEntryBody_at (f : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (recodeVecEntryBody f) i (pairT c x) ≐
      recode (entry (inst2 f i x) c) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT c x] (recode (vecEntryBody f)) ≐ _
  rw [subst_recode]
  exact recode_congr_local (vecEntryBody_at f i c x)

private theorem sum_recode_eq (A : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (recode A) N x ≐ RationalFiniteSum.sum A N x := by
  ipra_induct N using [RationalFiniteSum.subst_sum]
  · exact (RationalFiniteSum.sum_zero (recode A) x).eqTrans (RationalFiniteSum.sum_zero A x).eqSymm
  · ipra_scope k sh Δ shifting [x]
    have h1 := RationalFiniteSum.sum_succ (Γ := Δ) (recode A) k x'
    have h2 := RationalFiniteSum.sum_succ (Γ := Δ) A k x'
    have ht : Δ ⊢[PRAAx] RationalFiniteSum.term (recode A) k x' ≐
        recode (RationalFiniteSum.term A k x') := by
      simp only [RationalFiniteSum.term, inst2, subst_recode]
      exact .eqRefl _
    exact h1.eqTrans ((add_congr Prf.hyp0 ht).eqTrans
      ((RationalDivision.add_recode_right _ _).eqTrans h2.eqSymm))

theorem rationalVectorSum_reindex_perm {p q f g : PTm 2} {d N x y z : PTm n}
    (hp : Γ ⊢[PRAAx] RationalPermutationSum.permutes p q N z)
    (hr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      reduce (Syn.shift d) (inst2 g (inst2 p (var 0) (Syn.shift z)) (Syn.shift y)) ≐
        reduce (Syn.shift d) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalVectorSum f d N x ≐ rationalVectorSum g d N y := by
  refine rationalVectorSum_eq_of_entries f g d N N x y ?_
  ipra_bind c hc with [hp, hr] shifting [d, N, x, y, z]
    using [subst_entry, subst_rationalVectorSum, RationalPermutationSum.subst_permutes]
  have hc' : (lt c d' :: List.map Fm.shift Γ) ⊢[PRAAx] lt c d' := hc
  have h1 := (rationalVectorSum_at f (N := N') (x := x') hc').eqTrans
    (sum_recode_eq (vecEntryBody f) N' (pairT c x')).eqSymm
  have h2 := (rationalVectorSum_at g (N := N') (x := y') hc').eqTrans
    (sum_recode_eq (vecEntryBody g) N' (pairT c y')).eqSymm
  have hreidx : (lt c d' :: List.map Fm.shift Γ) ⊢[PRAAx]
      RationalPermutationSum.reindexes (recodeVecEntryBody g) (recodeVecEntryBody f) p N'
        (pairT c y') (pairT c x') z' := by
    unfold RationalPermutationSum.reindexes
    ipra_enter [hi] with [hr, hc] using [subst_lt, subst_inst2, subst_pairT]
    let Δ2 := lt (var 0) (Syn.shift N') :: List.map Fm.shift (lt c d' :: List.map Fm.shift Γ)
    have hc2 : Δ2 ⊢[PRAAx] lt (Syn.shift c) (Syn.shift d') := by
      simpa only [Δ2, c, d', N', shift_eq_subst, Fm.shift, subst_lt, Syn.subst_var, List.map_cons, List.map_map, Fin.succ_zero_eq_one] using hc
    have hpt : Δ2 ⊢[PRAAx]
        reduce (Syn.shift d') (inst2 g (inst2 p (var 0) (Syn.shift z')) (Syn.shift y')) ≐
          reduce (Syn.shift d') (inst2 f (var 0) (Syn.shift x')) := by
      have h' := Prf.allE (var 0) hr
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_reduce, subst_inst2,
        Syn.subst_var, Syn.inst_zero, subst_inst_up_up_shift_2] at h'
      simpa only [Δ2, c, d', N', x', y', z', shift_eq_subst, Fm.shift, subst_lt, Syn.subst_var, List.map_cons, List.map_map] using h'.impE hi
    have hrec : Δ2 ⊢[PRAAx]
        recode (entry (inst2 g (inst2 p (var 0) (Syn.shift z')) (Syn.shift y')) (Syn.shift c)) ≐
          recode (entry (inst2 f (var 0) (Syn.shift x')) (Syn.shift c)) :=
      (reduce_at _ hc2).eqSymm.eqTrans ((entry_congr hpt (.eqRefl _)).eqTrans (reduce_at _ hc2))
    simpa only [Δ2, c, d', N', x', y', z', shift_eq_subst, Fm.shift, subst_lt, List.map_cons, List.map_map] using
      (recodeVecEntryBody_at g (inst2 p (var 0) (Syn.shift z')) (Syn.shift c) (Syn.shift y')).eqTrans
        (hrec.eqTrans (recodeVecEntryBody_at f (var 0) (Syn.shift c) (Syn.shift x')).eqSymm)
  exact h1.eqTrans ((RationalPermutationSum.sum_eq hp hreidx).eqSymm.eqTrans h2.eqSymm)

def indFilterVecBody (K f : PTm 2) : PTm 2 :=
  itePos (inst2 K (var 0) (fstT (sndT (var 1))))
    (inst2 f (var 0) (sndT (sndT (var 1))))
    (rationalZero (fstT (var 1)))

def selVecBody (K f : PTm 2) : PTm 2 :=
  inst2 f (sel K (var 0) (fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

private theorem indFilterVecBody_at (K f : PTm 2) (i d x xf : PTm n) :
    Γ ⊢[PRAAx] inst2 (indFilterVecBody K f) i (pairT d (pairT x xf)) ≐
      itePos (inst2 K i x) (inst2 f i xf) (rationalZero d) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT d (pairT x xf)] (indFilterVecBody K f) ≐ _
  simp only [indFilterVecBody, subst_itePos, subst_inst2, subst_rationalZero,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := fst_pair (Γ := Γ) d (pairT x xf)
  have hx := (fst_congr (snd_pair (Γ := Γ) d (pairT x xf))).eqTrans (fst_pair x xf)
  have hxf := (snd_congr (snd_pair (Γ := Γ) d (pairT x xf))).eqTrans (snd_pair x xf)
  exact itePos_congr (congrInst2 K (.eqRefl i) hx) (congrInst2 f (.eqRefl i) hxf)
    (by ipra_rw [hd] using [subst_rationalZero])

private theorem selVecBody_at (K f : PTm 2) (j N x xf : PTm n) :
    Γ ⊢[PRAAx] inst2 (selVecBody K f) j (pairT N (pairT x xf)) ≐
      inst2 f (sel K j N x) xf := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT N (pairT x xf)] (selVecBody K f) ≐ _
  simp only [selVecBody, subst_inst2, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hN := fst_pair (Γ := Γ) N (pairT x xf)
  have hx := (fst_congr (snd_pair (Γ := Γ) N (pairT x xf))).eqTrans (fst_pair x xf)
  have hxf := (snd_congr (snd_pair (Γ := Γ) N (pairT x xf))).eqTrans (snd_pair x xf)
  have hsel : Γ ⊢[PRAAx] sel K j (fstT (pairT N (pairT x xf))) (fstT (sndT (pairT N (pairT x xf)))) ≐
      sel K j N x := by
    ipra_rw [hN, hx] using [subst_sel_local]
  exact congrInst2 f (by simpa only [subst_sel_local, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hsel) hxf

theorem rationalVectorSum_filtered_rank_sum (K f : PTm 2) (d N x xf : PTm n) :
    Γ ⊢[PRAAx] rationalVectorSum (indFilterVecBody K f) d N (pairT d (pairT x xf)) ≐
      rationalVectorSum (selVecBody K f) d (rank K N x) (pairT N (pairT x xf)) := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k N ⟶
      rationalVectorSum (indFilterVecBody K f) d k (pairT d (pairT x xf)) ≐
        rationalVectorSum (selVecBody K f) d (rank K k x) (pairT N (pairT x xf)) := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_rationalVectorSum, subst_rank_local, subst_pairT]
    · refine .impI ?_
      have hz : (le zero N :: Γ) ⊢[PRAAx]
          rationalVectorSum (selVecBody K f) d (rank K zero x) (pairT N (pairT x xf)) ≐
            rationalVectorSum (selVecBody K f) d zero (pairT N (pairT x xf)) := by
        ipra_rw [rank_zero K x] using [subst_rationalVectorSum]
      exact (rational_vector_sum_zero _ d _).eqTrans (hz.eqTrans (rational_vector_sum_zero _ d _)).eqSymm
    · ipra_step [ih] using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_rationalVectorSum, subst_rank_local, subst_pairT]
      ipra_scope j sh Δ0 shifting [d, N, x, xf]
      refine .impI ?_
      let Δ := le (succ j) N' :: Δ0
      have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] rationalVectorSum (indFilterVecBody K f) d' j (pairT d' (pairT x' xf')) ≐
          rationalVectorSum (selVecBody K f) d' (rank K j x') (pairT N' (pairT x' xf')) :=
        ih.wk.impE (le_of_lt hj)
      have hL : Δ ⊢[PRAAx] rationalVectorSum (indFilterVecBody K f) d' (succ j) (pairT d' (pairT x' xf')) ≐
          rationalAdd d' (rationalVectorSum (indFilterVecBody K f) d' j (pairT d' (pairT x' xf')))
            (itePos (inst2 K j x') (inst2 f j xf') (rationalZero d')) :=
        (rational_vector_sum_succ (indFilterVecBody K f) d' j (pairT d' (pairT x' xf'))).eqTrans
          (rationalAdd_congr (.eqRefl d') (.eqRefl _) (indFilterVecBody_at K f j d' x' xf'))
      refine .orE (eq_or_ne (inst2 K j x') zero) ?_ ?_
      · let Δ0' := (inst2 K j x' ≐ zero) :: Δ
        have hsg0 : Δ0' ⊢[PRAAx] LeanProofs.IPRA.Signum.sg (inst2 K j x') ≐ zero :=
          sg_of_zero_local Prf.hyp0
        have hrk : Δ0' ⊢[PRAAx] rank K (succ j) x' ≐ rank K j x' :=
          (rank_succ K j x').eqTrans ((congrAdd (.eqRefl _) hsg0).eqTrans (add_zero _))
        have hite : Δ0' ⊢[PRAAx] itePos (inst2 K j x') (inst2 f j xf') (rationalZero d') ≐ rationalZero d' :=
          (itePos_congr Prf.hyp0 (.eqRefl _) (.eqRefl _)).eqTrans (itePos_zero _ _)
        have hRk : Δ0' ⊢[PRAAx] rationalVectorSum (selVecBody K f) d' (rank K (succ j) x') (pairT N' (pairT x' xf')) ≐
            rationalVectorSum (selVecBody K f) d' (rank K j x') (pairT N' (pairT x' xf')) := by
          ipra_rw [hrk] using [subst_rationalVectorSum]
        refine of_exact Δ0' d' (reduce_vectorSum _ d' (succ j) _) (reduce_vectorSum _ d' (rank K (succ j) x') _) ?_
        change ofVector Δ0' d' (rationalVectorSum (indFilterVecBody K f) d' (succ j) (pairT d' (pairT x' xf'))) =
          ofVector Δ0' d' (rationalVectorSum (selVecBody K f) d' (rank K (succ j) x') (pairT N' (pairT x' xf')))
        rw [of_congr Δ0' d' hL.wk, of_add, of_congr Δ0' d' hite, of_zero,
            of_congr Δ0' d' hih.wk, of_congr Δ0' d' hRk]
        ring
      · let Δ1' := neg (inst2 K j x' ≐ zero) :: Δ
        have hne : Δ1' ⊢[PRAAx] neg (inst2 K j x' ≐ zero) := Prf.hyp0
        have hsg1 : Δ1' ⊢[PRAAx] LeanProofs.IPRA.Signum.sg (inst2 K j x') ≐ one :=
          sg_of_ne_local hne
        have hrk : Δ1' ⊢[PRAAx] rank K (succ j) x' ≐ succ (rank K j x') :=
          (rank_succ K j x').eqTrans ((congrAdd (.eqRefl _) hsg1).eqTrans ((add_succ _ zero).eqTrans (congrSucc (add_zero _))))
        have hsel : Δ1' ⊢[PRAAx] inst2 (selVecBody K f) (rank K j x') (pairT N' (pairT x' xf')) ≐
            inst2 f j xf' :=
          (selVecBody_at K f (rank K j x') N' x' xf').eqTrans
            (congrInst2 f (sel_rank K hj.wk hne) (.eqRefl xf'))
        have hite : Δ1' ⊢[PRAAx] itePos (inst2 K j x') (inst2 f j xf') (rationalZero d') ≐ inst2 f j xf' :=
          itePos_of_ne_zero hne _ _
        have hRk : Δ1' ⊢[PRAAx] rationalVectorSum (selVecBody K f) d' (rank K (succ j) x') (pairT N' (pairT x' xf')) ≐
            rationalVectorSum (selVecBody K f) d' (succ (rank K j x')) (pairT N' (pairT x' xf')) := by
          ipra_rw [hrk] using [subst_rationalVectorSum]
        refine of_exact Δ1' d' (reduce_vectorSum _ d' (succ j) _) (reduce_vectorSum _ d' (rank K (succ j) x') _) ?_
        change ofVector Δ1' d' (rationalVectorSum (indFilterVecBody K f) d' (succ j) (pairT d' (pairT x' xf'))) =
          ofVector Δ1' d' (rationalVectorSum (selVecBody K f) d' (rank K (succ j) x') (pairT N' (pairT x' xf')))
        rw [of_congr Δ1' d' hL.wk, of_add, of_congr Δ1' d' hite, of_congr Δ1' d' hih.wk,
            of_congr Δ1' d' hRk,
            of_congr Δ1' d' (rational_vector_sum_succ (selVecBody K f) d' (rank K j x') _),
            of_add, of_congr Δ1' d' hsel]
  exact (hupto N).impE (le_refl N)

private def filteredMapBody (K L F : PTm 2) : PTm 2 :=
  let src := fstT (var 1)
  let dst := sndT (var 1)
  let N := fstT src
  let x := fstT (sndT src)
  let u := sndT (sndT src)
  let y := fstT (sndT dst)
  rank L (inst2 F (sel K (var 0) N x) u) y

private theorem filteredMapBody_at (K L F : PTm 2) (i N x u M y v : PTm n) :
    Γ ⊢[PRAAx] inst2 (filteredMapBody K L F) i (pairT (pairT N (pairT x u)) (pairT M (pairT y v))) ≐
      rank L (inst2 F (sel K i N x) u) y := by
  let z := pairT (pairT N (pairT x u)) (pairT M (pairT y v))
  have hs := fst_pair (Γ := Γ) (pairT N (pairT x u)) (pairT M (pairT y v))
  have hd := snd_pair (Γ := Γ) (pairT N (pairT x u)) (pairT M (pairT y v))
  have hN := (fst_congr hs).eqTrans (fst_pair N (pairT x u))
  have hx := (fst_congr (snd_congr hs)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair x u))
  have hu := (snd_congr (snd_congr hs)).eqTrans ((snd_congr (snd_pair _ _)).eqTrans (snd_pair x u))
  have hy := (fst_congr (snd_congr hd)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair y v))
  change Γ ⊢[PRAAx] Syn.subst ![i, z] (filteredMapBody K L F) ≐ _
  simp only [filteredMapBody, subst_rank_local, subst_inst2, subst_sel_local,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw [hN, hx, hu, hy] using [subst_rank_local, subst_inst2, subst_sel_local]

theorem rationalVectorSum_filtered_eq {K L F G f g : PTm 2}
    {d N M x y u v xf xg : PTm n}
    (h1 : Γ ⊢[PRAAx] retractsVia K L F G N M x y u v)
    (h2 : Γ ⊢[PRAAx] retractsVia L K G F M N y x v u)
    (hval : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
      reduce (Syn.shift d) (inst2 f (var 0) (Syn.shift xf)) ≐
        reduce (Syn.shift d) (inst2 g (inst2 F (var 0) (Syn.shift u)) (Syn.shift xg)))) :
    Γ ⊢[PRAAx] rationalVectorSum (indFilterVecBody K f) d N (pairT d (pairT x xf)) ≐
      rationalVectorSum (indFilterVecBody L g) d M (pairT d (pairT y xg)) := by
  have hL := rationalVectorSum_filtered_rank_sum (Γ := Γ) K f d N x xf
  have hR := rationalVectorSum_filtered_rank_sum (Γ := Γ) L g d M y xg
  have hrank : Γ ⊢[PRAAx] rank K N x ≐ rank L M y := rank_eq_via h1 h2
  let pMap : PTm 2 := filteredMapBody K L F
  let qMap : PTm 2 :=
    let dst := sndT (var 1)
    let src := fstT (var 1)
    let M := fstT dst; let y := fstT (sndT dst); let v := sndT (sndT dst)
    let x := fstT (sndT src)
    rank K (inst2 G (sel L (var 0) M y) v) x
  let zP := pairT (pairT N (pairT x u)) (pairT M (pairT y v))
  have hq_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (j N' x' u' M' y' v' : PTm m),
      Δ ⊢[PRAAx] inst2 qMap j (pairT (pairT N' (pairT x' u')) (pairT M' (pairT y' v'))) ≐
        rank K (inst2 G (sel L j M' y') v') x' := by
    intro m Δ j N' x' u' M' y' v'
    have hs := fst_pair (Γ := Δ) (pairT N' (pairT x' u')) (pairT M' (pairT y' v'))
    have hd := snd_pair (Γ := Δ) (pairT N' (pairT x' u')) (pairT M' (pairT y' v'))
    have hM := (fst_congr hd).eqTrans (fst_pair M' (pairT y' v'))
    have hy := (fst_congr (snd_congr hd)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair y' v'))
    have hv := (snd_congr (snd_congr hd)).eqTrans ((snd_congr (snd_pair _ _)).eqTrans (snd_pair y' v'))
    have hx := (fst_congr (snd_congr hs)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair x' u'))
    change Δ ⊢[PRAAx] Syn.subst ![j, pairT (pairT N' (pairT x' u')) (pairT M' (pairT y' v'))] qMap ≐ _
    simp only [qMap, subst_rank_local, subst_inst2, subst_sel_local, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [hM, hy, hv, hx] using [subst_rank_local, subst_inst2, subst_sel_local]
  have hp_emb : Γ ⊢[PRAAx] embeds pMap qMap (rank K N x) (rank L M y) zP := by
    unfold embeds
    ipra_enter [hi] with [h1] using [subst_lt, subst_inst2, subst_pairT, subst_rank_local, subst_retractsVia]
    let i : PTm (n + 1) := var 0
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
    let zP1 := pairT (pairT (s1 N) (pairT (s1 x) (s1 u))) (pairT (s1 M) (pairT (s1 y) (s1 v)))
    have hsp := sel_spec K hi
    have hret := retractsVia_at h1 hsp.andE₁ hsp.andE₂.andE₁
    let j := inst2 F (sel K i (s1 N) (s1 x)) (s1 u)
    let rj := rank L j (s1 y)
    have hmp := filteredMapBody_at (Γ := lt i (rank K (s1 N) (s1 x)) :: List.map Fm.shift Γ) K L F i (s1 N) (s1 x) (s1 u) (s1 M) (s1 y) (s1 v)
    have hrj_lt := rank_lt_size L hret.andE₁ hret.andE₂.andE₁
    have hsel_j := sel_rank L hret.andE₁ hret.andE₂.andE₁
    have hq_inv : _ ⊢[PRAAx] inst2 qMap (inst2 pMap i zP1) zP1 ≐ i :=
      (congrInst2 qMap hmp (.eqRefl _)).eqTrans
        ((hq_at rj (s1 N) (s1 x) (s1 u) (s1 M) (s1 y) (s1 v)).eqTrans
          ((by ipra_rw [hsel_j, hret.andE₂.andE₂] using [subst_rank_local, subst_inst2, subst_sel_local] :
              _ ⊢[PRAAx] rank K (inst2 G (sel L rj (s1 M) (s1 y)) (s1 v)) (s1 x) ≐
                rank K (sel K i (s1 N) (s1 x)) (s1 x)).eqTrans
            hsp.andE₂.andE₂))
    simpa only [i, zP1, zP, s1, subst_pairT, rank] using .andI (lt_congr hmp.eqSymm (.eqRefl _) hrj_lt) hq_inv
  have hq_emb : Γ ⊢[PRAAx] embeds qMap pMap (rank L M y) (rank K N x) zP := by
    unfold embeds
    ipra_enter [hj] with [h2] using [subst_lt, subst_inst2, subst_pairT, subst_rank_local, subst_retractsVia]
    let j : PTm (n + 1) := var 0
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
    let zP1 := pairT (pairT (s1 N) (pairT (s1 x) (s1 u))) (pairT (s1 M) (pairT (s1 y) (s1 v)))
    have hsp := sel_spec L hj
    have hret := retractsVia_at h2 hsp.andE₁ hsp.andE₂.andE₁
    let i := inst2 G (sel L j (s1 M) (s1 y)) (s1 v)
    let ri := rank K i (s1 x)
    have hmq : (lt (var 0) (ap2 (sumF (LeanProofs.IPRA.Foundations.BoundedReflection.sgB L)) (subst (fun i => var i.succ) M) (subst (fun i => var i.succ) y)) :: List.map Fm.shift Γ) ⊢[PRAAx]
        inst2 qMap j zP1 ≐ ri := by
      simpa only [j, s1, rank, shift_eq_subst, subst_ap2] using
        hq_at (Δ := lt j (Syn.shift (rank L M y)) :: List.map Fm.shift Γ) j (s1 N) (s1 x) (s1 u) (s1 M) (s1 y) (s1 v)
    have hri_lt := rank_lt_size K hret.andE₁ hret.andE₂.andE₁
    have hsel_i := sel_rank K hret.andE₁ hret.andE₂.andE₁
    have hp_inv : (lt (var 0) (ap2 (sumF (LeanProofs.IPRA.Foundations.BoundedReflection.sgB L)) (subst (fun i => var i.succ) M) (subst (fun i => var i.succ) y)) :: List.map Fm.shift Γ) ⊢[PRAAx]
        inst2 pMap (inst2 qMap j zP1) zP1 ≐ j :=
      (congrInst2 pMap hmq (.eqRefl _)).eqTrans
        ((filteredMapBody_at K L F ri (s1 N) (s1 x) (s1 u) (s1 M) (s1 y) (s1 v)).eqTrans
          ((by ipra_rw [hsel_i, hret.andE₂.andE₂] using [subst_rank_local, subst_inst2, subst_sel_local] :
              (lt (var 0) (ap2 (sumF (LeanProofs.IPRA.Foundations.BoundedReflection.sgB L)) (subst (fun i => var i.succ) M) (subst (fun i => var i.succ) y)) :: List.map Fm.shift Γ) ⊢[PRAAx]
                rank L (inst2 F (sel K ri (s1 N) (s1 x)) (s1 u)) (s1 y) ≐
                  rank L (sel L j (s1 M) (s1 y)) (s1 y)).eqTrans
            hsp.andE₂.andE₂))
    simpa only [j, zP1, zP, s1, subst_pairT, rank] using .andI (lt_congr hmq.eqSymm (.eqRefl _) hri_lt) hp_inv
  have hperm := RationalPermutationSum.of_embeddings hp_emb hq_emb
  have hreidx : Γ ⊢[PRAAx]
      rationalVectorSum (selVecBody K f) d (rank K N x) (pairT N (pairT x xf)) ≐
        rationalVectorSum (selVecBody L g) d (rank K N x) (pairT M (pairT y xg)) := by
    refine rationalVectorSum_reindex_perm hperm ?_
    ipra_enter [hi] with [h1, hval] using [subst_lt, subst_reduce, subst_inst2, subst_pairT, subst_rank_local, subst_retractsVia]
    let i : PTm (n + 1) := var 0
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
    have hsp := sel_spec K hi
    have hret := retractsVia_at h1 hsp.andE₁ hsp.andE₂.andE₁
    have hmp := filteredMapBody_at (Γ := lt i (rank K (s1 N) (s1 x)) :: List.map Fm.shift Γ) K L F i (s1 N) (s1 x) (s1 u) (s1 M) (s1 y) (s1 v)
    have hsel_j := sel_rank L hret.andE₁ hret.andE₂.andE₁
    have hg_at := (congrInst2 (selVecBody L g) hmp (.eqRefl _)).eqTrans
      ((selVecBody_at L g _ (s1 M) (s1 y) (s1 xg)).eqTrans
        (congrInst2 g hsel_j (.eqRefl _)))
    have hf_at := selVecBody_at (Γ := lt i (rank K (s1 N) (s1 x)) :: List.map Fm.shift Γ) K f i (s1 N) (s1 x) (s1 xf)
    have hpt : (lt i (rank K (s1 N) (s1 x)) :: List.map Fm.shift Γ) ⊢[PRAAx]
        reduce (s1 d) (inst2 f (sel K i (s1 N) (s1 x)) (s1 xf)) ≐
          reduce (s1 d) (inst2 g (inst2 F (sel K i (s1 N) (s1 x)) (s1 u)) (s1 xg)) := by
      let tSel := sel K i (s1 N) (s1 x)
      have h' : (lt i (rank K (s1 N) (s1 x)) :: List.map Fm.shift Γ) ⊢[PRAAx]
          lt tSel (s1 N) ⟶ (inst2 K tSel (s1 x) ≐ zero ⟶ Fm.bot) ⟶
            reduce (s1 d) (inst2 f tSel (s1 xf)) ≐ reduce (s1 d) (inst2 g (inst2 F tSel (s1 u)) (s1 xg)) := by
        have h0 := Prf.allE tSel hval
        simpa only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_reduce,
          subst_inst2, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          subst_inst_up_shift_2, shift_eq_subst, i, s1, rank, subst_ap2] using h0
      have hlt_s : (lt i (rank K (s1 N) (s1 x)) :: List.map Fm.shift Γ) ⊢[PRAAx] lt tSel (s1 N) :=
        by simpa only [tSel, i, s1, rank, shift_eq_subst, subst_ap2] using hsp.andE₁
      have hne_s : (lt i (rank K (s1 N) (s1 x)) :: List.map Fm.shift Γ) ⊢[PRAAx]
          (inst2 K tSel (s1 x) ≐ zero ⟶ Fm.bot) :=
        by simpa only [tSel, i, s1, rank, neg, shift_eq_subst, subst_ap2] using hsp.andE₂.andE₁
      exact (h'.impE hlt_s).impE hne_s
    simpa only [i, s1, pMap, zP, rank, shift_eq_subst, subst_pairT, subst_ap2] using
      (reduce_congr hg_at).eqTrans (hpt.eqSymm.eqTrans (reduce_congr hf_at.eqSymm))
  have hmid : Γ ⊢[PRAAx] rationalVectorSum (selVecBody L g) d (rank K N x) (pairT M (pairT y xg)) ≐
      rationalVectorSum (selVecBody L g) d (rank L M y) (pairT M (pairT y xg)) := by
    ipra_rw [hrank] using [subst_rationalVectorSum]
  exact hL.eqTrans (hreidx.eqTrans (hmid.eqTrans hR.eqSymm))

def gridProdVecBody (f g : PTm 2) : PTm 2 :=
  let d := fstT (fstT (var 1))
  let A := sndT (fstT (var 1))
  let xf := fstT (sndT (var 1))
  let yg := sndT (sndT (var 1))
  times d (inst2 f (rem (var 0) A) xf) (inst2 g (quo (var 0) A) yg)

private theorem gridProdVecBody_at (f g : PTm 2) (d A xf yg t : PTm n) :
    Γ ⊢[PRAAx] inst2 (gridProdVecBody f g) t (pairT (pairT d A) (pairT xf yg)) ≐
      times d (inst2 f (rem t A) xf) (inst2 g (quo t A) yg) := by
  change Γ ⊢[PRAAx] Syn.subst ![t, pairT (pairT d A) (pairT xf yg)] (gridProdVecBody f g) ≐ _
  simp only [gridProdVecBody, subst_times, subst_inst2, subst_rem_local, subst_quo_local,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := (fst_congr (fst_pair (Γ := Γ) (pairT d A) (pairT xf yg))).eqTrans (fst_pair d A)
  have hA := (snd_congr (fst_pair (Γ := Γ) (pairT d A) (pairT xf yg))).eqTrans (snd_pair d A)
  have hxf := (fst_congr (snd_pair (Γ := Γ) (pairT d A) (pairT xf yg))).eqTrans (fst_pair xf yg)
  have hyg := (snd_congr (snd_pair (Γ := Γ) (pairT d A) (pairT xf yg))).eqTrans (snd_pair xf yg)
  exact times_congr hd
    (congrInst2 f (rem_congr (.eqRefl t) hA) hxf)
    (congrInst2 g (congrAp2 quoF (.eqRefl t) hA) hyg)

theorem rationalVectorSum_grid_product (f g : PTm 2) {d A B xf yg : PTm n}
    (_hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] rationalVectorSum (gridProdVecBody f g) d (A * B) (pairT (pairT d A) (pairT xf yg)) ≐
      times d (rationalVectorSum f d A xf) (rationalVectorSum g d B yg) := by
  ipra_induct B using [subst_rationalVectorSum, subst_times, subst_pairT, PTm.subst_mul]
  · have hmz : Γ ⊢[PRAAx] rationalVectorSum (gridProdVecBody f g) d (A * zero) (pairT (pairT d A) (pairT xf yg)) ≐
        rationalVectorSum (gridProdVecBody f g) d zero (pairT (pairT d A) (pairT xf yg)) := by
      ipra_rw [mul_zero] using [subst_rationalVectorSum]
    refine of_exact Γ d (reduce_vectorSum _ d (A * zero) _) (reduce_product _ d _ _) ?_
    rw [of_congr Γ d hmz, of_congr Γ d (rational_vector_sum_zero _ d _), of_zero,
        of_times, of_congr Γ d (rational_vector_sum_zero g d yg), of_zero]
    ring
  · ipra_scope k sh Δ shifting [d, A, xf, yg]
    have hsp := (by ipra_rw [mul_succ] using [subst_rationalVectorSum] :
        Δ ⊢[PRAAx] rationalVectorSum (gridProdVecBody f g) d' (A' * succ k) (pairT (pairT d' A') (pairT xf' yg')) ≐
          rationalVectorSum (gridProdVecBody f g) d' (A' * k + A') (pairT (pairT d' A') (pairT xf' yg'))).eqTrans
      (rationalVectorSum_split_at (gridProdVecBody f g) d' (A' * k) A' (pairT (pairT d' A') (pairT xf' yg')))
    have htail : Δ ⊢[PRAAx]
        rationalVectorSum (shiftVecBody (gridProdVecBody f g)) d' A' (pairT (A' * k) (pairT (pairT d' A') (pairT xf' yg'))) ≐
        times d' (rationalVectorSum f d' A' xf') (inst2 g k yg') := by
      refine Prf.eqTrans ?_ (rationalVectorSum_mul_right f d' (inst2 g k yg') A' xf').eqSymm
      refine rationalVectorSum_congr _ _ ?_
      ipra_enter [hr] using [subst_lt, subst_reduce, subst_inst2, subst_pairT, PTm.subst_mul]
      have h1 : (lt (var 0) (Syn.shift A') :: List.map Fm.shift Δ) ⊢[PRAAx]
          inst2 (shiftVecBody (gridProdVecBody f g)) (var 0) (pairT (Syn.shift A' * Syn.shift k) (pairT (pairT (Syn.shift d') (Syn.shift A')) (pairT (Syn.shift xf') (Syn.shift yg')))) ≐
          inst2 (gridProdVecBody f g) (Syn.shift A' * Syn.shift k + var 0) (pairT (pairT (Syn.shift d') (Syn.shift A')) (pairT (Syn.shift xf') (Syn.shift yg'))) :=
        shiftVecBody_at (gridProdVecBody f g) (Syn.shift A' * Syn.shift k) (var 0) (pairT (pairT (Syn.shift d') (Syn.shift A')) (pairT (Syn.shift xf') (Syn.shift yg')))
      have h2 := gridProdVecBody_at (Γ := lt (var 0) (Syn.shift A') :: List.map Fm.shift Δ) f g (Syn.shift d') (Syn.shift A') (Syn.shift xf') (Syn.shift yg')
        (Syn.shift A' * Syn.shift k + var 0)
      have hcomm : (lt (var 0) (Syn.shift A') :: List.map Fm.shift Δ) ⊢[PRAAx]
          Syn.shift A' * Syn.shift k + var 0 ≐ var 0 + Syn.shift A' * Syn.shift k :=
        add_comm _ _
      have hrem := (rem_congr hcomm (.eqRefl _)).eqTrans (pair_rem_local hr)
      have hquo := (congrAp2 quoF hcomm (.eqRefl _)).eqTrans (pair_quo_local hr)
      have h3 := mulRightVecBody_at (Γ := lt (var 0) (Syn.shift A') :: List.map Fm.shift Δ) f (Syn.shift d') (inst2 g (Syn.shift k) (Syn.shift yg')) (var 0) (Syn.shift xf')
      refine reduce_congr ?_
      simp only [shift_eq_subst] at h1 h2 h3 ⊢
      exact h1.eqTrans (h2.eqTrans ((times_congr (.eqRefl _) (congrInst2 f hrem (.eqRefl _)) (congrInst2 g hquo (.eqRefl _))).eqTrans h3.eqSymm))
    refine of_exact Δ d' (reduce_vectorSum _ d' (A' * succ k) _) (reduce_product _ d' _ _) ?_
    have hih : Δ ⊢[PRAAx] rationalVectorSum (gridProdVecBody f g) d' (A' * k) (pairT (pairT d' A') (pairT xf' yg')) ≐
        times d' (rationalVectorSum f d' A' xf') (rationalVectorSum g d' k yg') := by
      simpa only [Δ, d', A', k, xf', yg', sh, shift_eq_subst, subst_pairT, PTm.subst_mul, subst_rationalVectorSum] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    simpa only [Δ, d', A', k, xf', yg', sh, shift_eq_subst, subst_pairT, PTm.subst_mul, subst_rationalVectorSum] using (by
      rw [of_congr Δ d' hsp, of_add, of_congr Δ d' hih, of_congr Δ d' htail,
          of_times, of_times, of_times, of_congr Δ d' (rational_vector_sum_succ g d' k yg'), of_add]
      ring
      : ofVector Δ d' (rationalVectorSum (gridProdVecBody f g) d' (A' * succ k) (pairT (pairT d' A') (pairT xf' yg'))) =
        ofVector Δ d' (times d' (rationalVectorSum f d' A' xf') (rationalVectorSum g d' (succ k) yg')))

def embedVecBody (f : PTm 2) : PTm 2 :=
  embedVector (fstT (fstT (var 1))) (sndT (fstT (var 1))) (inst2 f (var 0) (sndT (var 1)))

private theorem embedVecBody_at (f : PTm 2) (M F k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (embedVecBody f) k (pairT (pairT M F) x) ≐
      embedVector M F (inst2 f k x) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT (pairT M F) x] (embedVecBody f) ≐ _
  simp only [embedVecBody, subst_embedVector, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (embedVector (var 0) (var 1) (inst2 f (var 2) (var 3)) : PTm 4)
    with [(fst_congr (fst_pair _ _)).eqTrans (fst_pair M F),
          (snd_congr (fst_pair _ _)).eqTrans (snd_pair M F),
          .eqRefl k, snd_pair _ _]
    using [subst_embedVector, subst_inst2]

theorem embedVector_vectorSum (f : PTm 2) {M F N x : PTm n}
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] embedVector M F (rationalVectorSum f M N x) ≐
      rationalVectorSum (embedVecBody f) (M * F) N (pairT (pairT M F) x) := by
  ipra_induct N using [subst_embedVector, subst_rationalVectorSum, subst_pairT, PTm.subst_mul]
  · have h0 : Γ ⊢[PRAAx] embedVector M F (rationalVectorSum f M zero x) ≐ embedVector M F (rationalZero M) := by
      ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl M, .eqRefl F, rational_vector_sum_zero f M x]
        using [subst_embedVector]
    exact h0.eqTrans ((embedVector_zero M F).eqTrans (rational_vector_sum_zero (embedVecBody f) (M * F) _).eqSymm)
  · ipra_scope k sh Δ shifting [M, F, x]
    have h1 : Δ ⊢[PRAAx] embedVector M' F' (rationalVectorSum f M' (succ k) x') ≐
        embedVector M' F' (rationalAdd M' (rationalVectorSum f M' k x') (inst2 f k x')) := by
      ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl M', .eqRefl F', rational_vector_sum_succ f M' k x']
        using [subst_embedVector]
    have hF' : Δ ⊢[PRAAx] le one F' := by
      have hs : List.map Fm.shift Γ ⊢[PRAAx] le one F' := by
        have h0 := Prf.shift hF
        simpa only [Fm.shift, subst_le, subst_one_local, F', sh, shift_eq_subst] using h0
      exact hs.wk
    have h2 := embedVector_add M' F' (rationalVectorSum f M' k x') (inst2 f k x') hF'
    have hih : Δ ⊢[PRAAx] embedVector M' F' (rationalVectorSum f M' k x') ≐
        rationalVectorSum (embedVecBody f) (M' * F') k (pairT (pairT M' F') x') := by
      simpa only [Δ, M', F', k, x', sh, shift_eq_subst, subst_pairT, PTm.subst_mul] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have h3 := rationalAdd_congr (.eqRefl (M' * F')) hih (embedVecBody_at f M' F' k x').eqSymm
    simpa only [Δ, M', F', k, x', sh, shift_eq_subst, subst_pairT, PTm.subst_mul] using
      h1.eqTrans (h2.eqTrans (h3.eqTrans (rational_vector_sum_succ (embedVecBody f) (M' * F') k (pairT (pairT M' F') x')).eqSymm))

def dilateVecBody (f : PTm 2) : PTm 2 :=
  dilate (fstT (fstT (var 1))) (sndT (fstT (var 1))) (inst2 f (var 0) (sndT (var 1)))

private theorem dilateVecBody_at (f : PTm 2) (d u k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (dilateVecBody f) k (pairT (pairT d u) x) ≐
      dilate d u (inst2 f k x) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT (pairT d u) x] (dilateVecBody f) ≐ _
  simp only [dilateVecBody, subst_dilate, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (dilate (var 0) (var 1) (inst2 f (var 2) (var 3)) : PTm 4)
    with [(fst_congr (fst_pair _ _)).eqTrans (fst_pair d u),
          (snd_congr (fst_pair _ _)).eqTrans (snd_pair d u),
          .eqRefl k, snd_pair _ _]
    using [subst_dilate, subst_inst2]

theorem dilate_vectorSum (f : PTm 2) (d u N x : PTm n) :
    Γ ⊢[PRAAx] dilate d u (rationalVectorSum f d N x) ≐
      rationalVectorSum (dilateVecBody f) d N (pairT (pairT d u) x) := by
  ipra_induct N using [subst_dilate, subst_rationalVectorSum, subst_pairT]
  · have h0 : Γ ⊢[PRAAx] dilate d u (rationalVectorSum f d zero x) ≐ dilate d u (rationalZero d) := by
      ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl d, .eqRefl u, rational_vector_sum_zero f d x]
        using [subst_dilate]
    exact h0.eqTrans ((dilate_zero d u).eqTrans (rational_vector_sum_zero (dilateVecBody f) d _).eqSymm)
  · ipra_scope k sh Δ shifting [d, u, x]
    have h1 : Δ ⊢[PRAAx] dilate d' u' (rationalVectorSum f d' (succ k) x') ≐
        dilate d' u' (rationalAdd d' (rationalVectorSum f d' k x') (inst2 f k x')) := by
      ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl d', .eqRefl u', rational_vector_sum_succ f d' k x']
        using [subst_dilate]
    have h2 := dilate_add (Γ := Δ) d' u' (rationalVectorSum f d' k x') (inst2 f k x')
    have hih : Δ ⊢[PRAAx] dilate d' u' (rationalVectorSum f d' k x') ≐
        rationalVectorSum (dilateVecBody f) d' k (pairT (pairT d' u') x') := by
      simpa only [Δ, d', u', k, x', sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have h3 := rationalAdd_congr (.eqRefl d') hih (dilateVecBody_at f d' u' k x').eqSymm
    simpa only [Δ, d', u', k, x', sh, shift_eq_subst, subst_pairT] using
      h1.eqTrans (h2.eqTrans (h3.eqTrans (rational_vector_sum_succ (dilateVecBody f) d' k (pairT (pairT d' u') x')).eqSymm))

def conjVecBody (f : PTm 2) : PTm 2 :=
  cyclicConjugate (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))

private theorem conjVecBody_at (f : PTm 2) (d k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (conjVecBody f) k (pairT d x) ≐
      cyclicConjugate d (inst2 f k x) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT d x] (conjVecBody f) ≐ _
  simp only [conjVecBody, subst_cyclicConjugate, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (cyclicConjugate (var 0) (inst2 f (var 1) (var 2)) : PTm 3)
    with [fst_pair d x, .eqRefl k, snd_pair d x]
    using [subst_cyclicConjugate, subst_inst2]

theorem conjugate_vectorSum (f : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (rationalVectorSum f d N x) ≐
      rationalVectorSum (conjVecBody f) d N (pairT d x) := by
  ipra_induct N using [subst_cyclicConjugate, subst_rationalVectorSum, subst_pairT]
  · have h0 : Γ ⊢[PRAAx] cyclicConjugate d (rationalVectorSum f d zero x) ≐ cyclicConjugate d (rationalZero d) := by
      ipra_congr (cyclicConjugate (var 0) (var 1) : PTm 2)
        with [.eqRefl d, rational_vector_sum_zero f d x]
        using [subst_cyclicConjugate]
    exact h0.eqTrans ((cyclic_conjugate_zero d).eqTrans (rational_vector_sum_zero (conjVecBody f) d _).eqSymm)
  · ipra_scope k sh Δ shifting [d, x]
    have h1 : Δ ⊢[PRAAx] cyclicConjugate d' (rationalVectorSum f d' (succ k) x') ≐
        cyclicConjugate d' (rationalAdd d' (rationalVectorSum f d' k x') (inst2 f k x')) := by
      ipra_congr (cyclicConjugate (var 0) (var 1) : PTm 2)
        with [.eqRefl d', rational_vector_sum_succ f d' k x']
        using [subst_cyclicConjugate]
    have h2 := cyclic_conjugate_add (Γ := Δ) d' (rationalVectorSum f d' k x') (inst2 f k x')
    have hih : Δ ⊢[PRAAx] cyclicConjugate d' (rationalVectorSum f d' k x') ≐
        rationalVectorSum (conjVecBody f) d' k (pairT d' x') := by
      simpa only [Δ, d', k, x', sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have h3 := rationalAdd_congr (.eqRefl d') hih (conjVecBody_at f d' k x').eqSymm
    simpa only [Δ, d', k, x', sh, shift_eq_subst, subst_pairT] using
      h1.eqTrans (h2.eqTrans (h3.eqTrans (rational_vector_sum_succ (conjVecBody f) d' k (pairT d' x')).eqSymm))

/-! ## Section 3 — Iterated cyclic vector products (`cyclicVecProd`) -/

private def cyclicVecProdBase : PTm 1 := rationalBasis (fstT (var 0)) zero

private def cyclicVecProdStep (f : PTm 2) : PTm 3 :=
  times (fstT (var 2)) (var 1) (inst2 f (var 0) (sndT (var 2)))

/-- Iterated cyclic product `∏_{i < r} f(i, x)` in the cyclic algebra of dimension `d`. -/
def cyclicVecProd (f : PTm 2) (d r x : PTm n) : PTm n :=
  ap2 (rec2 cyclicVecProdBase (cyclicVecProdStep f)) r (pairT d x)

ipra_subst cyclicVecProd [subst_ap2, subst_pairT]

theorem cyclicVecProd_zero (f : PTm 2) (d x : PTm n) :
    Γ ⊢[PRAAx] cyclicVecProd f d zero x ≐ rationalBasis d zero := by
  unfold cyclicVecProd
  refine (rec2_zero cyclicVecProdBase (cyclicVecProdStep f) (pairT d x)).eqTrans ?_
  ipra_eval [cyclicVecProdBase, subst_rationalBasis]

theorem cyclicVecProd_succ (f : PTm 2) (d r x : PTm n) :
    Γ ⊢[PRAAx] cyclicVecProd f d (succ r) x ≐
      times d (cyclicVecProd f d r x) (inst2 f r x) := by
  unfold cyclicVecProd
  refine (rec2_succ cyclicVecProdBase (cyclicVecProdStep f) r (pairT d x)).eqTrans ?_
  simp only [cyclicVecProdStep, subst_times, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact times_congr (fst_pair d x) (.eqRefl _) (congrInst2 f (.eqRefl r) (snd_pair d x))

theorem cyclicVecProd_reduce (f : PTm 2) (d r x : PTm n) :
    Γ ⊢[PRAAx] reduce d (cyclicVecProd f d r x) ≐ cyclicVecProd f d r x := by
  ipra_induct r using [subst_reduce, subst_cyclicVecProd]
  · exact (reduce_congr (cyclicVecProd_zero f d x)).eqTrans
      ((reduce_basis_zero d).eqTrans (cyclicVecProd_zero f d x).eqSymm)
  · ipra_scope k sh Δ shifting [d, x]
    have hstep := cyclicVecProd_succ (Γ := Δ) f d' k x'
    exact (reduce_congr hstep).eqTrans ((reduce_product _ d' _ _).eqTrans hstep.eqSymm)

theorem cyclicVecProd_congr (f g : PTm 2) {d r x y : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      reduce (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) ≐
        reduce (Syn.shift d) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] cyclicVecProd f d r x ≐ cyclicVecProd g d r y := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k r ⟶
      cyclicVecProd f d k x ≐ cyclicVecProd g d k y := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd]
    · exact .impI ((cyclicVecProd_zero f d x).eqTrans (cyclicVecProd_zero g d y).eqSymm)
    · ipra_step [ih] with [h] using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd]
      ipra_scope j sh Δ0 shifting [d, r, x, y]
      refine .impI ?_
      let Δ := le (succ j) r' :: Δ0
      have hj : Δ ⊢[PRAAx] lt j r' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] cyclicVecProd f d' j x' ≐ cyclicVecProd g d' j y' :=
        ih.wk.impE (le_of_lt hj)
      have hpt : Δ ⊢[PRAAx] reduce d' (inst2 f j x') ≐ reduce d' (inst2 g j y') := by
        have h' := Prf.allE j (h.wk (ψ := le (succ j) r'))
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_reduce, subst_inst2,
          Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_2] at h'
        exact h'.impE (by simpa only [Δ, Δ0, r', shift_eq_subst] using hj)
      refine of_exact Δ d' (cyclicVecProd_reduce f d' (succ j) x') (cyclicVecProd_reduce g d' (succ j) y') ?_
      simp only [← shift_eq_subst] at hih hpt ⊢
      rw [of_congr Δ d' (cyclicVecProd_succ f d' j x'),
          of_congr Δ d' (cyclicVecProd_succ g d' j y'),
          of_times, of_times, of_congr Δ d' hih, (of_eq Δ d').mpr hpt]
  exact (hupto r).impE (le_refl r)

theorem cyclicVecProd_one_of_all_one (f : PTm 2) {d r x : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      reduce (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) ≐ rationalBasis (Syn.shift d) zero)) :
    Γ ⊢[PRAAx] cyclicVecProd f d r x ≐ rationalBasis d zero := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k r ⟶
      cyclicVecProd f d k x ≐ rationalBasis d zero := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, subst_rationalBasis]
    · exact .impI (cyclicVecProd_zero f d x)
    · ipra_step [ih] with [h]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, subst_rationalBasis]
      ipra_scope j sh Δ0 shifting [d, r, x]
      refine .impI ?_
      let Δ := le (succ j) r' :: Δ0
      have hj : Δ ⊢[PRAAx] lt j r' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] cyclicVecProd f d' j x' ≐ rationalBasis d' zero :=
        ih.wk.impE (le_of_lt hj)
      have hpt : Δ ⊢[PRAAx] reduce d' (inst2 f j x') ≐ rationalBasis d' zero := by
        have h' := Prf.allE j (h.wk (ψ := le (succ j) r'))
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_reduce, subst_inst2,
          subst_rationalBasis, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_2] at h'
        exact h'.impE (by simpa only [Δ, Δ0, r', shift_eq_subst] using hj)
      refine of_exact Δ d' (cyclicVecProd_reduce f d' (succ j) x') (reduce_basis_zero d') ?_
      simp only [← shift_eq_subst] at hih hpt ⊢
      rw [of_congr Δ d' (cyclicVecProd_succ f d' j x'), of_times,
          of_congr Δ d' hih, (of_eq Δ d').mpr (hpt.eqTrans (reduce_basis_zero d').eqSymm),
          of_one]
      ring
  exact (hupto r).impE (le_refl r)

theorem cyclicVecProd_split_at (f : PTm 2) (d a b x : PTm n) :
    Γ ⊢[PRAAx] cyclicVecProd f d (a + b) x ≐
      times d (cyclicVecProd f d a x) (cyclicVecProd (shiftVecBody f) d b (pairT a x)) := by
  ipra_induct b using [subst_cyclicVecProd, subst_times, subst_pairT, PTm.subst_add]
  · have hz : Γ ⊢[PRAAx] cyclicVecProd f d (a + zero) x ≐ cyclicVecProd f d a x := by
      ipra_rw [add_zero] using [subst_cyclicVecProd]
    refine of_exact Γ d (cyclicVecProd_reduce f d (a + zero) x) (reduce_product _ d _ _) ?_
    rw [of_congr Γ d hz, of_times, of_congr Γ d (cyclicVecProd_zero _ d _), of_one]
    ring
  · ipra_scope k sh Δ shifting [d, a, x]
    have hlhs : Δ ⊢[PRAAx] cyclicVecProd f d' (a' + succ k) x' ≐
        times d' (cyclicVecProd f d' (a' + k) x') (inst2 f (a' + k) x') :=
      (by ipra_rw [add_succ] using [subst_cyclicVecProd] :
          Δ ⊢[PRAAx] cyclicVecProd f d' (a' + succ k) x' ≐ cyclicVecProd f d' (succ (a' + k)) x').eqTrans
        (cyclicVecProd_succ f d' (a' + k) x')
    refine of_exact Δ d' (cyclicVecProd_reduce f d' (a' + succ k) x') (reduce_product _ d' _ _) ?_
    have hih : Δ ⊢[PRAAx] cyclicVecProd f d' (a' + k) x' ≐
        times d' (cyclicVecProd f d' a' x') (cyclicVecProd (shiftVecBody f) d' k (pairT a' x')) := by
      simpa only [Δ, d', a', k, x', sh, shift_eq_subst, subst_pairT, PTm.subst_add, subst_cyclicVecProd] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    simpa only [Δ, d', a', k, x', sh, shift_eq_subst, subst_pairT, PTm.subst_add, subst_cyclicVecProd] using (by
      rw [of_congr Δ d' hlhs, of_times, of_congr Δ d' hih, of_times,
          of_times, of_congr Δ d' (cyclicVecProd_succ (shiftVecBody f) d' k (pairT a' x')),
          of_times, of_congr Δ d' (shiftVecBody_at f a' k x')]
      ring
      : ofVector Δ d' (cyclicVecProd f d' (a' + succ k) x') =
        ofVector Δ d' (times d' (cyclicVecProd f d' a' x') (cyclicVecProd (shiftVecBody f) d' (succ k) (pairT a' x'))))

def prodPairVecBody (f g : PTm 2) : PTm 2 :=
  times (fstT (var 1))
    (inst2 f (var 0) (fstT (sndT (var 1))))
    (inst2 g (var 0) (sndT (sndT (var 1))))

private theorem prodPairVecBody_at (f g : PTm 2) (d k x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (prodPairVecBody f g) k (pairT d (pairT x y)) ≐
      times d (inst2 f k x) (inst2 g k y) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT d (pairT x y)] (prodPairVecBody f g) ≐ _
  simp only [prodPairVecBody, subst_times, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact times_congr (fst_pair d (pairT x y))
    (congrInst2 f (.eqRefl k) ((fst_congr (snd_pair _ _)).eqTrans (fst_pair x y)))
    (congrInst2 g (.eqRefl k) ((snd_congr (snd_pair _ _)).eqTrans (snd_pair x y)))

theorem cyclicVecProd_mul_distrib (f g : PTm 2) (d r x y : PTm n) :
    Γ ⊢[PRAAx] cyclicVecProd (prodPairVecBody f g) d r (pairT d (pairT x y)) ≐
      times d (cyclicVecProd f d r x) (cyclicVecProd g d r y) := by
  ipra_induct r using [subst_cyclicVecProd, subst_times, subst_pairT]
  · refine of_exact Γ d (cyclicVecProd_reduce _ d zero _) (reduce_product _ d _ _) ?_
    rw [of_congr Γ d (cyclicVecProd_zero _ d _), of_one,
        of_times, of_congr Γ d (cyclicVecProd_zero f d x),
        of_congr Γ d (cyclicVecProd_zero g d y), of_one]
    ring
  · ipra_scope k sh Δ shifting [d, x, y]
    refine of_exact Δ d' (cyclicVecProd_reduce _ d' (succ k) _) (reduce_product _ d' _ _) ?_
    have hih : Δ ⊢[PRAAx] cyclicVecProd (prodPairVecBody f g) d' k (pairT d' (pairT x' y')) ≐
        times d' (cyclicVecProd f d' k x') (cyclicVecProd g d' k y') := by
      simpa only [Δ, d', k, x', y', sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    simpa only [Δ, d', k, x', y', sh, shift_eq_subst, subst_pairT] using (by
      rw [of_congr Δ d' (cyclicVecProd_succ (prodPairVecBody f g) d' k (pairT d' (pairT x' y'))),
          of_times, of_congr Δ d' hih, of_times,
          of_congr Δ d' (prodPairVecBody_at f g d' k x' y'), of_times,
          of_times, of_congr Δ d' (cyclicVecProd_succ f d' k x'),
          of_congr Δ d' (cyclicVecProd_succ g d' k y'), of_times, of_times]
      ring
      : ofVector Δ d' (cyclicVecProd (prodPairVecBody f g) d' (succ k) (pairT d' (pairT x' y'))) =
        ofVector Δ d' (times d' (cyclicVecProd f d' (succ k) x') (cyclicVecProd g d' (succ k) y')))

def skipVecBody (f : PTm 2) : PTm 2 :=
  itePos (eqb (var 0) (sndT (fstT (var 1))))
    (rationalBasis (fstT (fstT (var 1))) zero)
    (inst2 f (var 0) (sndT (var 1)))

private theorem skipVecBody_eq (f : PTm 2) {d k i : PTm n} (x : PTm n) (h : Γ ⊢[PRAAx] i ≐ k) :
    Γ ⊢[PRAAx] inst2 (skipVecBody f) i (pairT (pairT d k) x) ≐ rationalBasis d zero := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT (pairT d k) x] (skipVecBody f) ≐ _
  simp only [skipVecBody, subst_itePos, subst_eqb, subst_rationalBasis, subst_inst2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := (fst_congr (fst_pair (Γ := Γ) (pairT d k) x)).eqTrans (fst_pair d k)
  have hk := (snd_congr (fst_pair (Γ := Γ) (pairT d k) x)).eqTrans (snd_pair d k)
  have hb := eqb_of_eq (h.eqTrans hk.eqSymm)
  simp only [PTm.subst_zero]
  have hbas : Γ ⊢[PRAAx] rationalBasis (fstT (fstT (pairT (pairT d k) x))) zero ≐ rationalBasis d zero := by
    ipra_rw [hd] using [subst_rationalBasis]
  exact (itePos_congr hb hbas (.eqRefl _)).eqTrans (itePos_succ zero _ _)

private theorem skipVecBody_ne (f : PTm 2) {d k i : PTm n} (x : PTm n) (h : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] inst2 (skipVecBody f) i (pairT (pairT d k) x) ≐ inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT (pairT d k) x] (skipVecBody f) ≐ _
  simp only [skipVecBody, subst_itePos, subst_eqb, subst_rationalBasis, subst_inst2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hk := (snd_congr (fst_pair (Γ := Γ) (pairT d k) x)).eqTrans (snd_pair d k)
  have hx := snd_pair (Γ := Γ) (pairT d k) x
  have hb := eqb_of_ne (.impI (h.wk.impE (Prf.hyp0.eqTrans hk.wk)))
  exact (itePos_congr hb (.eqRefl _) (congrInst2 f (.eqRefl i) hx)).eqTrans (itePos_zero _ _)

theorem cyclicVecProd_extract_factor (f : PTm 2) {d r k x : PTm n} (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] cyclicVecProd f d r x ≐
      times d (inst2 f k x) (cyclicVecProd (skipVecBody f) d r (pairT (pairT d k) x)) := by
  have hpref : ∀ (m : PTm n), Γ ⊢[PRAAx] le m k ⟶
      cyclicVecProd f d m x ≐ cyclicVecProd (skipVecBody f) d m (pairT (pairT d k) x) := by
    intro m
    refine .impI (cyclicVecProd_congr f (skipVecBody f) ?_)
    ipra_enter [hi] using [subst_lt, subst_reduce, subst_inst2, subst_pairT]
    have hlt : _ ⊢[PRAAx] lt (var 0) (Syn.shift k) := lt_of_lt_of_le hi Prf.hyp0.wk
    have hne : _ ⊢[PRAAx] neg (var 0 ≐ Syn.shift k) :=
      .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) hlt.wk))
    exact reduce_congr (skipVecBody_ne f _ hne).eqSymm
  have hupto : ∀ (m : PTm n), Γ ⊢[PRAAx] le (succ k) m ⟶
      cyclicVecProd f d m x ≐
        times d (inst2 f k x) (cyclicVecProd (skipVecBody f) d m (pairT (pairT d k) x)) := by
    intro m
    ipra_induct m using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, subst_times, subst_pairT]
    · exact .impI (.botE _ (lt_irrefl zero _ (le_trans (Common.one_le_succ k) Prf.hyp0)))
    · ipra_step [ih] using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, subst_times, subst_pairT]
      ipra_scope j sh Δ0 shifting [d, k, x]
      refine .impI ?_
      let Δ := le (succ k') (succ j) :: Δ0
      refine .orE (eq_or_ne j k') ?_ ?_
      · let Δe := (j ≐ k') :: Δ
        have hjk : Δe ⊢[PRAAx] j ≐ k' := Prf.hyp0
        have hpk : Δe ⊢[PRAAx] cyclicVecProd f d' k' x' ≐
            cyclicVecProd (skipVecBody f) d' k' (pairT (pairT d' k') x') := by
          have : ∀ (m' : PTm (n + 1)), Δe ⊢[PRAAx] le m' k' ⟶
              cyclicVecProd f d' m' x' ≐ cyclicVecProd (skipVecBody f) d' m' (pairT (pairT d' k') x') := by
            intro m'
            refine .impI (cyclicVecProd_congr f (skipVecBody f) ?_)
            ipra_enter [hi] using [subst_lt, subst_reduce, subst_inst2, subst_pairT]
            have hlt : _ ⊢[PRAAx] lt (var 0) (Syn.shift k') := lt_of_lt_of_le hi Prf.hyp0.wk
            have hne : _ ⊢[PRAAx] neg (var 0 ≐ Syn.shift k') :=
              .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) hlt.wk))
            exact reduce_congr (skipVecBody_ne f _ hne).eqSymm
          exact (this k').impE (le_refl k')
        have hsj : Δe ⊢[PRAAx] succ j ≐ succ k' := congrSucc hjk
        refine of_exact Δe d' (cyclicVecProd_reduce f d' (succ j) x') (reduce_product _ d' _ _) ?_
        have hL1 : Δe ⊢[PRAAx] cyclicVecProd f d' (succ j) x' ≐ cyclicVecProd f d' (succ k') x' := by
          ipra_rw [hsj] using [subst_cyclicVecProd]
        have hR1 : Δe ⊢[PRAAx] cyclicVecProd (skipVecBody f) d' (succ j) (pairT (pairT d' k') x') ≐
            cyclicVecProd (skipVecBody f) d' (succ k') (pairT (pairT d' k') x') := by
          ipra_rw [hsj] using [subst_cyclicVecProd]
        simp only [← shift_eq_subst] at hL1 hR1 hpk ⊢
        change ofVector Δe d' (cyclicVecProd f d' (succ j) x') =
          ofVector Δe d' (times d' (inst2 f k' x') (cyclicVecProd (skipVecBody f) d' (succ j) (pairT (pairT d' k') x')))
        rw [of_congr Δe d' hL1, of_congr Δe d' (cyclicVecProd_succ f d' k' x'),
            of_times, of_congr Δe d' hpk,
            of_times, of_congr Δe d' hR1, of_congr Δe d' (cyclicVecProd_succ (skipVecBody f) d' k' (pairT (pairT d' k') x')),
            of_times, of_congr Δe d' (skipVecBody_eq f x' (.eqRefl k')), of_one]
        ring
      · let Δn := neg (j ≐ k') :: Δ
        have hne : Δn ⊢[PRAAx] neg (j ≐ k') := Prf.hyp0
        have hle_j : Δn ⊢[PRAAx] le (succ k') j := by
          have hle : Δn ⊢[PRAAx] le k' j := (succ_monus_succ k' j).eqSymm.eqTrans Prf.hyp1
          exact .orE (lt_or_eq_of_le hle) Prf.hyp0 (.botE _ (hne.wk.impE Prf.hyp0.eqSymm))
        have hih : Δn ⊢[PRAAx] cyclicVecProd f d' j x' ≐
            times d' (inst2 f k' x') (cyclicVecProd (skipVecBody f) d' j (pairT (pairT d' k') x')) :=
          ih.wk.wk.impE hle_j
        refine of_exact Δn d' (cyclicVecProd_reduce f d' (succ j) x') (reduce_product _ d' _ _) ?_
        simp only [← shift_eq_subst] at hih hne ⊢
        rw [of_congr Δn d' (cyclicVecProd_succ f d' j x'), of_times, of_congr Δn d' hih,
            of_times, of_times,
            of_congr Δn d' (cyclicVecProd_succ (skipVecBody f) d' j (pairT (pairT d' k') x')),
            of_times, of_congr Δn d' (skipVecBody_ne f x' hne)]
        ring
  exact (hupto r).impE hk

theorem cyclicVecProd_row_collapse (f g S : PTm 2) {d r s xf zS yg : PTm n}
    (hmatch : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      lt (inst2 S (var 0) (Syn.shift zS)) (Syn.shift s) ⋏
      (reduce (Syn.shift d) (inst2 f (var 0 * Syn.shift s + inst2 S (var 0) (Syn.shift zS)) (Syn.shift xf)) ≐
        reduce (Syn.shift d) (inst2 g (var 0) (Syn.shift yg))) ⋏
      Fm.all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
        neg (var 0 ≐ inst2 S (var 1) (Syn.shift (Syn.shift zS))) ⟶
        reduce (Syn.shift (Syn.shift d)) (inst2 f (var 1 * Syn.shift (Syn.shift s) + var 0) (Syn.shift (Syn.shift xf))) ≐
          rationalBasis (Syn.shift (Syn.shift d)) zero))) :
    Γ ⊢[PRAAx] cyclicVecProd f d (r * s) xf ≐ cyclicVecProd g d r yg := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k r ⟶
      cyclicVecProd f d (k * s) xf ≐ cyclicVecProd g d k yg := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, PTm.subst_mul]
    · exact .impI ((by ipra_rw [zero_mul] using [subst_cyclicVecProd] :
          _ ⊢[PRAAx] cyclicVecProd f d (zero * s) xf ≐ cyclicVecProd f d zero xf).eqTrans
        ((cyclicVecProd_zero f d xf).eqTrans (cyclicVecProd_zero g d yg).eqSymm))
    · ipra_step [ih] with [hmatch]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, PTm.subst_mul]
      ipra_scope k0 sh Δ0 shifting [d, r, s, xf, zS, yg]
      refine .impI ?_
      let Δ := le (succ k0) r' :: Δ0
      have hk_lt : Δ ⊢[PRAAx] lt k0 r' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] cyclicVecProd f d' (k0 * s') xf' ≐ cyclicVecProd g d' k0 yg' :=
        ih.wk.impE (le_of_lt hk_lt)
      have hmk := Prf.allE k0 (hmatch.wk (ψ := le (succ k0) r'))
      simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq,
        subst_lt, subst_reduce, subst_inst2, subst_rationalBasis, PTm.subst_add, PTm.subst_mul,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw, subst_up_shift_raw] at hmk
      have hmi := hmk.impE hk_lt
      let j₀ := inst2 S k0 zS'
      have hj₀_lt : Δ ⊢[PRAAx] lt j₀ s' := hmi.andE₁
      have hfac_eq : Δ ⊢[PRAAx] reduce d' (inst2 f (k0 * s' + j₀) xf') ≐ reduce d' (inst2 g k0 yg') :=
        hmi.andE₂.andE₁
      have hsp : Δ ⊢[PRAAx] cyclicVecProd f d' (succ k0 * s') xf' ≐
          times d' (cyclicVecProd f d' (k0 * s') xf')
            (cyclicVecProd (shiftVecBody f) d' s' (pairT (k0 * s') xf')) :=
        (by ipra_rw [succ_mul] using [subst_cyclicVecProd] :
            Δ ⊢[PRAAx] cyclicVecProd f d' (succ k0 * s') xf' ≐ cyclicVecProd f d' (k0 * s' + s') xf').eqTrans
          (cyclicVecProd_split_at f d' (k0 * s') s' xf')
      have hext := cyclicVecProd_extract_factor (shiftVecBody f) (d := d') (x := pairT (k0 * s') xf') hj₀_lt
      have hskip1 : Δ ⊢[PRAAx]
          cyclicVecProd (skipVecBody (shiftVecBody f)) d' s' (pairT (pairT d' j₀) (pairT (k0 * s') xf')) ≐
            rationalBasis d' zero := by
        refine cyclicVecProd_one_of_all_one _ ?_
        ipra_enter [hj] with [hmi] using [subst_lt, subst_reduce, subst_inst2, subst_pairT, subst_rationalBasis]
        refine .orE (eq_or_ne (var 0) (Syn.shift j₀)) ?_ ?_
        · exact (reduce_congr (skipVecBody_eq (shiftVecBody f) _ Prf.hyp0)).eqTrans (reduce_basis_zero _)
        · have hne : (neg (var 0 ≐ Syn.shift j₀) :: lt (var 0) (Syn.shift s') :: List.map Fm.shift Δ) ⊢[PRAAx] neg (var 0 ≐ Syn.shift j₀) := Prf.hyp0
          have hq := (Prf.allE (var 0) hmi.andE₂.andE₂).wk (ψ := neg (var 0 ≐ Syn.shift j₀))
          simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_reduce,
            subst_inst2, subst_rationalBasis, PTm.subst_zero, PTm.subst_add, PTm.subst_mul, Syn.subst_var,
            Syn.inst_zero, subst_inst_shift_raw, subst_up_shift_raw, shift_eq_subst] at hq
          have hjw : (neg (var 0 ≐ Syn.shift j₀) :: lt (var 0) (Syn.shift s') :: List.map Fm.shift Δ) ⊢[PRAAx] lt (var 0) (Syn.shift s') := hj.wk
          have hf1 := (hq.impE (by simpa only [j₀, s', zS', neg, shift_eq_subst, subst_inst2] using hjw)).impE (by simpa only [j₀, s', zS', neg, shift_eq_subst, subst_inst2] using hne)
          exact (reduce_congr (skipVecBody_ne (shiftVecBody f) _ hne)).eqTrans
            ((reduce_congr (shiftVecBody_at f _ (var 0) _)).eqTrans (by simpa only [d', j₀, s', xf', neg, shift_eq_subst, subst_inst2, PTm.subst_mul, subst_inst_shift_raw] using hf1))
      have hfac := shiftVecBody_at (Γ := Δ) f (k0 * s') j₀ xf'
      refine of_exact Δ d' (cyclicVecProd_reduce f d' (succ k0 * s') xf') (cyclicVecProd_reduce g d' (succ k0) yg') ?_
      simpa only [Δ, Δ0, d', s', k0, xf', yg', sh, shift_eq_subst, PTm.subst_mul] using (by
        rw [of_congr Δ d' hsp, of_times, of_congr Δ d' hih,
            of_congr Δ d' hext, of_times, of_congr Δ d' hfac,
            (of_eq Δ d').mpr hfac_eq,
            of_congr Δ d' hskip1, of_one,
            of_congr Δ d' (cyclicVecProd_succ g d' k0 yg'), of_times]
        ring
        : ofVector Δ d' (cyclicVecProd f d' (succ k0 * s') xf') =
          ofVector Δ d' (cyclicVecProd g d' (succ k0) yg'))
  exact (hupto r).impE (le_refl r)

def natScaleBasisBody (c : PTm 2) : PTm 2 :=
  rationalScale (fstT (var 1)) (natCode (inst2 c (var 0) (sndT (var 1)))) (rationalBasis (fstT (var 1)) zero)

private theorem natScaleBasisBody_at (c : PTm 2) (d k y : PTm n) :
    Γ ⊢[PRAAx] inst2 (natScaleBasisBody c) k (pairT d y) ≐
      rationalScale d (natCode (inst2 c k y)) (rationalBasis d zero) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT d y] (natScaleBasisBody c) ≐ _
  simp only [natScaleBasisBody, subst_rationalScale, subst_natCode, subst_inst2,
    subst_rationalBasis, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact rationalScale_congr (fst_pair d y)
    (natCode_congr (congrInst2 c (.eqRefl k) (snd_pair d y)))
    (by have hf := fst_pair (Γ := Γ) d y; simp only [PTm.subst_zero]; ipra_rw [hf] using [subst_rationalBasis])

theorem cyclicVecProd_natScale_basis (c : PTm 2) (d r y : PTm n) :
    Γ ⊢[PRAAx] cyclicVecProd (natScaleBasisBody c) d r (pairT d y) ≐
      rationalScale d (natCode (ap2 (prodF c) r y)) (rationalBasis d zero) := by
  ipra_induct r using [subst_cyclicVecProd, subst_rationalScale, subst_natCode, subst_ap2, subst_pairT]
  · exact (cyclicVecProd_zero _ d _).eqTrans
      ((rationalScale_one d _ (reduce_basis_zero d)).eqSymm.eqTrans
        (rationalScale_congr (.eqRefl d) (natCode_congr (prod_zero c y).eqSymm) (.eqRefl _)))
  · ipra_scope k sh Δ shifting [d, y]
    have hstep : Δ ⊢[PRAAx] cyclicVecProd (natScaleBasisBody c) d' (succ k) (pairT d' y') ≐
        times d' (rationalScale d' (natCode (ap2 (prodF c) k y')) (rationalBasis d' zero))
          (rationalScale d' (natCode (inst2 c k y')) (rationalBasis d' zero)) :=
      (cyclicVecProd_succ (natScaleBasisBody c) d' k (pairT d' y')).eqTrans
        (times_congr (.eqRefl d') (by simpa only [Δ, d', k, y', sh, shift_eq_subst, subst_pairT, subst_rationalBasis, PTm.subst_zero] using (Prf.hyp0 : Δ ⊢[PRAAx] _)) (natScaleBasisBody_at c d' k y'))
    have hsc : Δ ⊢[PRAAx] times d' (rationalScale d' (natCode (ap2 (prodF c) k y')) (rationalBasis d' zero))
          (rationalScale d' (natCode (inst2 c k y')) (rationalBasis d' zero)) ≐
        rationalScale d' (natCode (ap2 (prodF c) (succ k) y')) (rationalBasis d' zero) :=
      (cyclic_product_scale_left d' (natCode (ap2 (prodF c) k y')) (rationalBasis d' zero) _).eqTrans
      ((rationalScale_congr (.eqRefl d') (.eqRefl _)
          (cyclic_product_scale_right d' (natCode (inst2 c k y')) (rationalBasis d' zero) (rationalBasis d' zero))).eqTrans
        ((rationalScale_mul_scale d' _ _ _).eqTrans
          (rationalScale_congr (.eqRefl d')
            ((natCode_multiply _ _).eqTrans (natCode_congr (prod_succ c k y').eqSymm))
            (reduce_basis_zero d'))))
    simpa only [Δ, d', k, y', sh, shift_eq_subst, subst_pairT, subst_rationalBasis, PTm.subst_zero] using hstep.eqTrans hsc

theorem cyclicVecProd_conjugate (f : PTm 2) {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (r x : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (cyclicVecProd f d r x) ≐
      cyclicVecProd (conjVecBody f) d r (pairT d x) := by
  ipra_induct r using [subst_cyclicConjugate, subst_cyclicVecProd, subst_pairT]
  · have h0 : Γ ⊢[PRAAx] cyclicConjugate d (cyclicVecProd f d zero x) ≐ cyclicConjugate d (rationalBasis d zero) := by
      ipra_congr (cyclicConjugate (var 0) (var 1) : PTm 2)
        with [.eqRefl d, cyclicVecProd_zero f d x]
        using [subst_cyclicConjugate]
    exact h0.eqTrans ((cyclic_conjugate_basis_zero hd).eqTrans (cyclicVecProd_zero (conjVecBody f) d _).eqSymm)
  · ipra_scope k sh Δ shifting [d, x]
    have h1 : Δ ⊢[PRAAx] cyclicConjugate d' (cyclicVecProd f d' (succ k) x') ≐
        cyclicConjugate d' (times d' (cyclicVecProd f d' k x') (inst2 f k x')) := by
      ipra_congr (cyclicConjugate (var 0) (var 1) : PTm 2)
        with [.eqRefl d', cyclicVecProd_succ f d' k x']
        using [subst_cyclicConjugate]
    have hd' : Δ ⊢[PRAAx] le one d' := by
      have hs : List.map Fm.shift Γ ⊢[PRAAx] le one d' := by
        have h0 := Prf.shift hd
        simpa only [Fm.shift, subst_le, subst_one_local, d', sh, shift_eq_subst] using h0
      exact hs.wk
    have h2 := cyclic_conjugate_product_of_one_le hd' (cyclicVecProd f d' k x') (inst2 f k x')
    have hih : Δ ⊢[PRAAx] cyclicConjugate d' (cyclicVecProd f d' k x') ≐
        cyclicVecProd (conjVecBody f) d' k (pairT d' x') := by
      simpa only [Δ, d', k, x', sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have h3 := times_congr (.eqRefl d') hih (conjVecBody_at f d' k x').eqSymm
    simpa only [Δ, d', k, x', sh, shift_eq_subst, subst_pairT] using
      h1.eqTrans (h2.eqTrans (h3.eqTrans (cyclicVecProd_succ (conjVecBody f) d' k (pairT d' x')).eqSymm))

theorem cyclicVecProd_dilate (f : PTm 2) {d u : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) (r x : PTm n) :
    Γ ⊢[PRAAx] dilate d u (cyclicVecProd f d r x) ≐
      cyclicVecProd (dilateVecBody f) d r (pairT (pairT d u) x) := by
  ipra_induct r using [subst_dilate, subst_cyclicVecProd, subst_pairT]
  · have h0 : Γ ⊢[PRAAx] dilate d u (cyclicVecProd f d zero x) ≐ dilate d u (rationalBasis d zero) := by
      ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl d, .eqRefl u, cyclicVecProd_zero f d x]
        using [subst_dilate]
    exact h0.eqTrans ((dilate_basis_zero_of_one_le hd hu).eqTrans (cyclicVecProd_zero (dilateVecBody f) d _).eqSymm)
  · ipra_scope k sh Δ shifting [d, u, x]
    have hd' : Δ ⊢[PRAAx] le one d' := by
      have hs : List.map Fm.shift Γ ⊢[PRAAx] le one d' := by
        have h0 := Prf.shift hd
        simpa only [Fm.shift, subst_le, subst_one_local, d', sh, shift_eq_subst] using h0
      exact hs.wk
    have hu' : Δ ⊢[PRAAx] gcd u' d' ≐ one := by
      have hs : List.map Fm.shift Γ ⊢[PRAAx] gcd u' d' ≐ one := by
        exact shift_gcd_one hu
      exact hs.wk
    have h1 : Δ ⊢[PRAAx] dilate d' u' (cyclicVecProd f d' (succ k) x') ≐
        dilate d' u' (times d' (cyclicVecProd f d' k x') (inst2 f k x')) := by
      ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl d', .eqRefl u', cyclicVecProd_succ f d' k x']
        using [subst_dilate]
    have h2 := dilate_product_of_one_le hd' hu' (cyclicVecProd f d' k x') (inst2 f k x')
    have hih : Δ ⊢[PRAAx] dilate d' u' (cyclicVecProd f d' k x') ≐
        cyclicVecProd (dilateVecBody f) d' k (pairT (pairT d' u') x') := by
      simpa only [Δ, d', u', k, x', sh, shift_eq_subst, subst_pairT] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have h3 := times_congr (.eqRefl d') hih (dilateVecBody_at f d' u' k x').eqSymm
    simpa only [Δ, d', u', k, x', sh, shift_eq_subst, subst_pairT] using
      h1.eqTrans (h2.eqTrans (h3.eqTrans (cyclicVecProd_succ (dilateVecBody f) d' k (pairT (pairT d' u') x')).eqSymm))

theorem cyclicVecProd_mul_eigen (f c : PTm 2) {d r E x y : PTm n}
    (hE : Γ ⊢[PRAAx] reduce d E ≐ E)
    (heig : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      times (Syn.shift d) (Syn.shift E) (inst2 f (var 0) (Syn.shift x)) ≐
        rationalScale (Syn.shift d) (natCode (inst2 c (var 0) (Syn.shift y))) (Syn.shift E))) :
    Γ ⊢[PRAAx] times d E (cyclicVecProd f d r x) ≐
      rationalScale d (natCode (ap2 (prodF c) r y)) E := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k r ⟶
      times d E (cyclicVecProd f d k x) ≐
        rationalScale d (natCode (ap2 (prodF c) k y)) E := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_times,
      subst_cyclicVecProd, subst_rationalScale, subst_natCode, subst_ap2]
    · refine .impI ?_
      have h1 : (le zero r :: Γ) ⊢[PRAAx] times d E (cyclicVecProd f d zero x) ≐ E :=
        (times_congr (.eqRefl d) (.eqRefl E) (cyclicVecProd_zero f d x)).eqTrans
          ((cyclic_product_comm d E (rationalBasis d zero)).eqTrans hE.wk)
      have h2 : (le zero r :: Γ) ⊢[PRAAx] E ≐ rationalScale d (natCode (ap2 (prodF c) zero y)) E :=
        (rationalScale_one d E hE.wk).eqSymm.eqTrans
          (rationalScale_congr (.eqRefl d) (natCode_congr (prod_zero c y).eqSymm) (.eqRefl E))
      exact h1.eqTrans h2
    · ipra_step [ih] with [hE, heig]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_times, subst_cyclicVecProd,
          subst_rationalScale, subst_natCode, subst_ap2]
      ipra_scope j sh Δ0 shifting [d, r, E, x, y]
      refine .impI ?_
      let Δ := le (succ j) r' :: Δ0
      have hj : Δ ⊢[PRAAx] lt j r' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] times d' E' (cyclicVecProd f d' j x') ≐
          rationalScale d' (natCode (ap2 (prodF c) j y')) E' := ih.wk.impE (le_of_lt hj)
      have hej : Δ ⊢[PRAAx] times d' E' (inst2 f j x') ≐
          rationalScale d' (natCode (inst2 c j y')) E' := by
        have h' := Prf.allE j (heig.wk (ψ := le (succ j) r'))
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_times, subst_inst2,
          subst_rationalScale, subst_natCode, Syn.subst_var, Syn.inst_zero,
          subst_inst_up_shift_2] at h'
        exact h'.impE (by simpa only [Δ, Δ0, r', shift_eq_subst] using hj)
      have hassoc : Δ ⊢[PRAAx] times d' E' (cyclicVecProd f d' (succ j) x') ≐
          times d' (times d' E' (cyclicVecProd f d' j x')) (inst2 f j x') := by
        refine of_exact Δ d' (reduce_product _ d' _ _) (reduce_product _ d' _ _) ?_
        rw [of_congr Δ d' (times_congr (.eqRefl d') (.eqRefl E') (cyclicVecProd_succ f d' j x')),
            of_times, of_times, of_times, of_times]
        ring
      have hstep := hassoc.eqTrans
        ((times_congr (.eqRefl d') hih (.eqRefl _)).eqTrans
          ((cyclic_product_scale_left d' (natCode (ap2 (prodF c) j y')) E' (inst2 f j x')).eqTrans
            ((rationalScale_congr (.eqRefl d') (.eqRefl _) hej).eqTrans
              ((rationalScale_mul_scale d' _ _ E').eqTrans
                (rationalScale_congr (.eqRefl d')
                  ((natCode_multiply _ _).eqTrans (natCode_congr (prod_succ c j y').eqSymm))
                  (.eqRefl E'))))))
      exact hstep
  exact (hupto r).impE (le_refl r)

private def filtVecBody (f τ : PTm 2) : PTm 2 :=
  itePos (monus (fstT (fstT (var 1))) (inst2 τ (var 0) (sndT (fstT (var 1)))))
    (inst2 f (var 0) (sndT (var 1)))
    (rationalBasis (fstT (sndT (var 1))) zero)

theorem cyclicVecProd_reindex_perm {p q f g : PTm 2} {d r x y z : PTm n}
    (hp : Γ ⊢[PRAAx] RationalPermutationSum.permutes p q r z)
    (hr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      reduce (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) ≐
        reduce (Syn.shift d) (inst2 g (inst2 p (var 0) (Syn.shift z)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] cyclicVecProd f d r x ≐ cyclicVecProd g d r y := by
  let filtF : PTm 2 :=
    itePos (monus (fstT (fstT (var 1))) (inst2 q (var 0) (sndT (fstT (var 1)))))
      (inst2 g (var 0) (sndT (sndT (var 1))))
      (rationalBasis (fstT (sndT (var 1))) zero)
  have hfilt_lt : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {M j d' y' z' : PTm m},
      (Δ ⊢[PRAAx] lt (inst2 q j z') M) →
      (Δ ⊢[PRAAx] inst2 filtF j (pairT (pairT M z') (pairT d' y')) ≐ inst2 g j y') := by
    intro m Δ M j d' y' z' hlt
    change Δ ⊢[PRAAx] Syn.subst ![j, pairT (pairT M z') (pairT d' y')] filtF ≐ _
    simp only [filtF, subst_itePos, PTm.subst_monus, subst_inst2, subst_rationalBasis,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hM := (fst_congr (fst_pair (Γ := Δ) (pairT M z') (pairT d' y'))).eqTrans (fst_pair M z')
    have hz := (snd_congr (fst_pair (Γ := Δ) (pairT M z') (pairT d' y'))).eqTrans (snd_pair M z')
    have hy := (snd_congr (snd_pair (Γ := Δ) (pairT M z') (pairT d' y'))).eqTrans (snd_pair d' y')
    have hpos : Δ ⊢[PRAAx] le one (monus M (inst2 q j z')) := by
      refine .orE (lt_or_le (monus M (inst2 q j z')) one) ?_ Prf.hyp0
      have hle : (lt (monus M (inst2 q j z')) one :: Δ) ⊢[PRAAx] le M (inst2 q j z') :=
        lt_one_eq_zero Prf.hyp0
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt.wk hle))
    exact (itePos_of_one_le (le_congr (.eqRefl one) (congrMonus hM.eqSymm (congrInst2 q (.eqRefl j) hz.eqSymm)) hpos) _ _).eqTrans
      (congrInst2 g (.eqRefl j) hy)
  have hfilt_ge : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {M j d' y' z' : PTm m},
      (Δ ⊢[PRAAx] le M (inst2 q j z')) →
      (Δ ⊢[PRAAx] inst2 filtF j (pairT (pairT M z') (pairT d' y')) ≐ rationalBasis d' zero) := by
    intro m Δ M j d' y' z' hge
    change Δ ⊢[PRAAx] Syn.subst ![j, pairT (pairT M z') (pairT d' y')] filtF ≐ _
    simp only [filtF, subst_itePos, PTm.subst_monus, subst_inst2, subst_rationalBasis,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hM := (fst_congr (fst_pair (Γ := Δ) (pairT M z') (pairT d' y'))).eqTrans (fst_pair M z')
    have hz := (snd_congr (fst_pair (Γ := Δ) (pairT M z') (pairT d' y'))).eqTrans (snd_pair M z')
    have hd := (fst_congr (snd_pair (Γ := Δ) (pairT M z') (pairT d' y'))).eqTrans (fst_pair d' y')
    have hz0 : Δ ⊢[PRAAx] monus (fstT (fstT (pairT (pairT M z') (pairT d' y'))))
        (inst2 q j (sndT (fstT (pairT (pairT M z') (pairT d' y'))))) ≐ zero :=
      (congrMonus hM (congrInst2 q (.eqRefl j) hz)).eqTrans hge
    simp only [PTm.subst_zero]
    have hbas : Δ ⊢[PRAAx] rationalBasis (fstT (sndT (pairT (pairT M z') (pairT d' y')))) zero ≐ rationalBasis d' zero := by
      ipra_rw [hd] using [subst_rationalBasis]
    exact (itePos_congr hz0 (.eqRefl _) hbas).eqTrans (itePos_zero _ _)
  have hupto : ∀ (M : PTm n), Γ ⊢[PRAAx] le M r ⟶
      cyclicVecProd f d M x ≐ cyclicVecProd filtF d r (pairT (pairT M z) (pairT d y)) := by
    intro M
    ipra_induct M using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, subst_pairT]
    · refine .impI ((cyclicVecProd_zero f d x).eqTrans ?_)
      refine (cyclicVecProd_one_of_all_one filtF ?_).eqSymm
      ipra_enter [_hj] using [subst_lt, subst_reduce, subst_inst2, subst_pairT, subst_rationalBasis]
      exact (reduce_congr (hfilt_ge (zero_le _))).eqTrans (reduce_basis_zero _)
    · ipra_step [ih] with [hp, hr]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_cyclicVecProd, subst_pairT,
          RationalPermutationSum.subst_permutes]
      ipra_scope M0 sh Δ0 shifting [d, r, x, y, z]
      refine .impI ?_
      let Δ := le (succ M0) r' :: Δ0
      have hM_lt : Δ ⊢[PRAAx] lt M0 r' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] cyclicVecProd f d' M0 x' ≐
          cyclicVecProd filtF d' r' (pairT (pairT M0 z') (pairT d' y')) := ih.wk.impE (le_of_lt hM_lt)
      have hj₀_lt : Δ ⊢[PRAAx] lt (inst2 p M0 z') r' :=
        Analysis.GaussianRationalPermutationSum.range_at p r' z' M0 hp.wk.andE₁ hM_lt
      have hqj₀ : Δ ⊢[PRAAx] inst2 q (inst2 p M0 z') z' ≐ M0 :=
        Analysis.GaussianRationalPermutationSum.inverse_at p q r' z' M0 hp.wk.andE₂.andE₂.andE₁ hM_lt
      let j₀ := inst2 p M0 z'
      have hR0 := cyclicVecProd_extract_factor filtF (d := d') (x := pairT (pairT M0 z') (pairT d' y')) hj₀_lt
      have hR1 := cyclicVecProd_extract_factor filtF (d := d') (x := pairT (pairT (succ M0) z') (pairT d' y')) hj₀_lt
      have hskip0 := hfilt_ge (Δ := Δ) (M := M0) (j := j₀) (d' := d') (y' := y') (z' := z')
        (le_congr (.eqRefl M0) hqj₀.eqSymm (le_refl M0))
      have hskip1 := hfilt_lt (Δ := Δ) (M := succ M0) (j := j₀) (d' := d') (y' := y') (z' := z')
        (lt_congr hqj₀.eqSymm (.eqRefl (succ M0)) (le_refl (succ M0)))
      have hrest : Δ ⊢[PRAAx]
          cyclicVecProd (skipVecBody filtF) d' r' (pairT (pairT d' j₀) (pairT (pairT M0 z') (pairT d' y'))) ≐
          cyclicVecProd (skipVecBody filtF) d' r' (pairT (pairT d' j₀) (pairT (pairT (succ M0) z') (pairT d' y'))) := by
        refine cyclicVecProd_congr _ _ ?_
        ipra_enter [hj] with [hp := hp.wk, hqj₀] using [subst_lt, subst_reduce, subst_inst2, subst_pairT]
        have hpqj : _ ⊢[PRAAx] inst2 p (inst2 q (var 0) (Syn.shift z')) (Syn.shift z') ≐ var 0 :=
          Analysis.GaussianRationalPermutationSum.inverse_at q p _ _ (var 0) hp.andE₂.andE₂.andE₂ hj
        refine .orE (eq_or_ne (var 0) (Syn.shift j₀)) ?_ ?_
        · exact reduce_congr ((skipVecBody_eq filtF _ Prf.hyp0).eqTrans (skipVecBody_eq filtF _ Prf.hyp0).eqSymm)
        · have hne : (neg (var 0 ≐ Syn.shift j₀) :: lt (var 0) (Syn.shift r') :: List.map Fm.shift Δ) ⊢[PRAAx] neg (var 0 ≐ Syn.shift j₀) := Prf.hyp0
          have hsj0 : Syn.shift j₀ = inst2 p (Syn.shift M0) (Syn.shift z') := by
            simp only [j₀, shift_eq_subst, subst_inst2]
          have hneM : neg (var 0 ≐ Syn.shift j₀) :: _ ⊢[PRAAx] neg (inst2 q (var 0) (Syn.shift z') ≐ Syn.shift M0) :=
            .impI (hne.wk.impE (by rw [hsj0]; exact hpqj.wk.wk.eqSymm.eqTrans (congrInst2 p Prf.hyp0 (.eqRefl _))))
          refine reduce_congr ((skipVecBody_ne filtF _ hne).eqTrans
            (Prf.eqTrans ?_ (skipVecBody_ne filtF _ hne).eqSymm))
          refine .orE (lt_or_le (inst2 q (var 0) (Syn.shift z')) (Syn.shift M0)) ?_ ?_
          · exact (hfilt_lt Prf.hyp0).eqTrans (hfilt_lt (lt_of_lt_of_le Prf.hyp0 (le_succ_self _))).eqSymm
          · have hge1 : _ ⊢[PRAAx] le (succ (Syn.shift M0)) (inst2 q (var 0) (Syn.shift z')) :=
              .orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0 (.botE _ (hneM.wk.wk.impE Prf.hyp0.eqSymm))
            exact (hfilt_ge Prf.hyp0).eqTrans (hfilt_ge hge1).eqSymm
      have hfac_eq : Δ ⊢[PRAAx] reduce d' (inst2 f M0 x') ≐ reduce d' (inst2 g j₀ y') := by
        have h' := Prf.allE M0 (hr.wk (ψ := le (succ M0) r'))
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_reduce, subst_inst2,
          Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_2] at h'
        exact h'.impE (by simpa only [Δ, r', shift_eq_subst] using hM_lt)
      refine of_exact Δ d' (cyclicVecProd_reduce f d' (succ M0) x') (cyclicVecProd_reduce filtF d' r' _) ?_
      simp only [← shift_eq_subst] at hih hR0 hR1 hskip0 hskip1 hrest hfac_eq ⊢
      rw [of_congr Δ d' (cyclicVecProd_succ f d' M0 x'), of_times, of_congr Δ d' hih,
          of_congr Δ d' hR0, of_times, of_congr Δ d' hskip0, of_one,
          of_congr Δ d' hR1, of_times, of_congr Δ d' hskip1, of_congr Δ d' hrest,
          (of_eq Δ d').mpr hfac_eq]
      ring
  have hfin : Γ ⊢[PRAAx] cyclicVecProd filtF d r (pairT (pairT r z) (pairT d y)) ≐ cyclicVecProd g d r y := by
    refine cyclicVecProd_congr filtF g ?_
    ipra_enter [hj] with [hp] using [subst_lt, subst_reduce, subst_inst2, subst_pairT]
    have hqj := Analysis.GaussianRationalPermutationSum.range_at q _ _ (var 0) hp.andE₂.andE₁ hj
    exact reduce_congr (hfilt_lt hqj)
  exact ((hupto r).impE (le_refl r)).eqTrans hfin

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicVectorAlgebra
