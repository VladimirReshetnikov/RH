import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.MultiFactorFrobeniusPackets
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Rational-packet Gram readout, order-independence, unit-dilation equivariance, and grouped budgets

Proves the remaining general cyclic-algebra and rational-sum identities from
`pra/docs/reports/grh_ipra_proof/single_place_packets.md` (lines 193–218):

- **Section A** (9 theorems): scalar cancellation and readout linearity on the
  `E_L`-projected line (`projector_scale_cancel`, `projectorReadout_of_proj_eq`,
  `projectorReadout_zero`, `projectorReadout_add`, `projectorReadout_scale`,
  `projectorReadout_conjugate_unitInvariant`, `projector_unitInvariant_pairing`,
  `projectorReadout_unitInvariant_pairing`), plus positivity extraction
  `rational_sum_squares_zero_at`.
- **Section B** (8 theorems): closure of `rationalUnitInvariant` under addition,
  scaling, and bounded vector sums (`rationalAdd_unitInvariant`,
  `rationalScale_unitInvariant`, `rationalVectorSum_unitInvariant`), readout of
  vector sums (`projectorReadout_vectorSum`), projected Gram readout of paired
  unit-invariant vector sums (`cyclicPairingSum_mul_projector`,
  `readoutGramSum_eq_of_proj_eq`, `readoutGramSum_orthogonality`,
  `readoutGramSum_self_eq_nat`), and pointwise order-independence from matching
  projected pairings (`readout_eq_of_same_projected_pairing`).
- **Section C** (7 theorems): unit-dilation equivariance of Frobenius orbit
  vectors, period-refined embeddings, and multi-factor orbit products
  (`dilate_frobOrbitVec`, `dilate_embed_frobOrbitVec`,
  `multiFrobOrbitProd_zero`, `multiFrobOrbitProd_succ`,
  `dilate_multiFrobOrbitProd`), permutation-induced unit invariance of bounded
  vector sums (`rationalVectorSum_unitInvariant_of_perm`), and the master
  grouped-packet budget theorem (`grouped_packet_budget_of_projected_gram`).

Every theorem is proved directly inside `Prf PRAAx` with zero direct or
transitive imports from `AnalyticNumberTheory/GRH/`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Common (one_le_succ pos_of_one_le one_le_of_pos)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalSupMetric
  (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open LeanProofs.IPRA.Analysis.RationalArithmetic
  (add subst_add multiply subst_multiply negative subst_negative
   represents subst_represents add_guard multiply_guard
   add_value multiply_value productDenominator)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_congr multiply_congr add_commutative add_associative
   multiply_commutative multiply_associative multiply_add positive_product)
open LeanProofs.IPRA.Analysis.RationalDivision
  (divide subst_divide divide_congr subtract subst_subtract subtract_congr
   subtract_self reciprocal rationalEq_of_eq rationalEq_refl
   rationalEq_symm rationalEq_trans rationalEq_add_congr rationalEq_multiply_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin
  (rationalEq subst_rationalEq rationalLE denominator_positive)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (normalize subst_normalize normalize_preserves_value integerCode)
open LeanProofs.IPRA.Analysis.RationalNormalForm
  (wellFormed subst_wellFormed normalize_well_formed well_formed_unique
   normalize_fixed_point normalize_idempotent)
open LeanProofs.IPRA.Analysis.RationalSignedInteger
  (natCode subst_natCode natCode_represents natCode_congr natCode_add normalize_one)
open LeanProofs.IPRA.Analysis.RationalFiniteSum
  (term subst_term)
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
  (modSub subst_modSub modSub_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
  (rationalProjector subst_rationalProjector rationalProjector_zero
   rationalProjector_zero_nonzero rationalProjector_period_one
   rationalProjector_conjugate rationalUnitInvariant
   projectorReadout subst_projectorReadout
   projector_unit_invariant_readout projector_unit_invariant_readout_left
   projector_unit_invariant_conjugate cyclic_product_scale_right
   cyclic_product_scale_left projectorReadout_of_scale)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
  (frobOrbitVec subst_frobOrbitVec frobOrbitVec_at frobHitCount_unit_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private algebraic and shifting helpers -/

private theorem subst_inst_succ_id {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (fun i => Syn.inst t i.succ) u = u := by
  have h : (fun i => Syn.inst t i.succ) = Syn.var := by funext i; rfl
  rw [h, Syn.subst_id]

private theorem subst_shift_inst_succ_id {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (fun i => Syn.shift (Syn.inst t i.succ)) u = Syn.shift u := by
  have h : (fun i : Fin k => Syn.shift (Syn.inst t i.succ)) = (fun i => var i.succ) := by
    funext i; rfl
  rw [h]; rfl

private theorem subst_shift2_inst_succ_id {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (fun i => Syn.shift (Syn.shift (Syn.inst t i.succ))) u = Syn.shift (Syn.shift u) := by
  have h : (fun i : Fin k => Syn.shift (Syn.shift (Syn.inst t i.succ))) =
      (fun i => Syn.shift (var i.succ)) := by
    funext i; rfl
  rw [h]
  exact (Syn.shift_subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u).symm

private theorem subst_up_shift_eq {k : ℕ} (u : PTm k) :
    Syn.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1))))
      (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u) =
    Syn.shift (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u) :=
  Syn.subst_up_shift (fun i : Fin k => (var i.succ : PTm (k + 1))) u

private theorem subst_up_shift_fn {k : ℕ} (u : PTm k) :
    Syn.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1)))) (Syn.shift u) =
    Syn.shift (Syn.shift u) :=
  Syn.subst_up_shift (fun i : Fin k => (var i.succ : PTm (k + 1))) u

private theorem subst_up_shift_shift_eq {k : ℕ} (u : PTm k) :
    Syn.subst (Syn.up (fun i : Fin (k + 1) => (var i.succ : PTm (k + 2))))
      (Syn.subst (fun i : Fin k => Syn.shift (var i.succ : PTm (k + 1))) u) =
    Syn.subst (fun i : Fin (k + 1) => Syn.shift (var i.succ : PTm (k + 2)))
      (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u) := by
  simp only [Syn.shift, Syn.subst_subst]
  rfl

private theorem subst_up2_shift_eq {k : ℕ} (u : PTm k) :
    Syn.subst (Syn.up (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1)))))
      (Syn.subst (fun i : Fin (k + 1) => (var i.succ : PTm (k + 2)))
        (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u)) =
    Syn.shift (Syn.shift (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u)) := by
  simp only [Syn.shift, Syn.subst_subst]
  rfl

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_rationalLE_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    (rationalLE a b).subst σ = rationalLE (Syn.subst σ a) (Syn.subst σ b) := by
  simp [RationalArgmin.subst_rationalLE]

private theorem shift_gcd_one {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx]
      gcd (Syn.subst (fun k => var k.succ) a) (Syn.subst (fun k => var k.succ) b) ≐ one := by
  simpa only [Fm.shift, Fm.subst_eq, Gcd.subst_gcd, subst_one_local] using Prf.shift h

private theorem recode_congr_local {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] RationalArithmetic.recode a ≐ RationalArithmetic.recode b := by
  ipra_congr (RationalArithmetic.recode (var 0) : PTm 1)
    with [h] using [RationalArithmetic.subst_recode]

private theorem natCode_zero_den : Γ ⊢[PRAAx] denominatorOf (natCode zero : PTm n) ≐ one :=
  (congrSucc (congrSnd (normalize_one (ZT.ofNat zero)))).eqTrans (congrSucc (snd_pair _ zero))

private theorem natCode_zero_num : Γ ⊢[PRAAx] ZT.eq (numeratorOf (natCode zero : PTm n)) (ZT.ofNat zero) := by
  apply ZT.derive
  have hr := ZT.toZ_eq (natCode_represents (Γ := Γ) zero)
  have hd := natEq (natCode_zero_den (Γ := Γ))
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, hd, one, Q.mk_succ, Q.mk_zero,
    map_add, map_one, map_zero] at hr ⊢
  linear_combination -hr

private theorem sum_zero_natCode (A : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum A zero x ≐ natCode zero :=
  (RationalFiniteSum.sum_zero A x).eqTrans
    ((RationalIntegerNormalization.integerCode_congr
        (ZT.derive (by simp [ZT.natLit, ZT.ofNat, ZT.toZ, Q.mk_zero, map_zero]))).eqTrans
      (normalize_one (ZT.ofNat zero)).eqSymm)

private theorem rationalEq_scale_congr {α a b : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] rationalEq (multiply α a) (multiply α b) :=
  rationalEq_multiply_congr (rationalEq_refl α) h

private theorem projectorReadout_congr {L X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] projectorReadout L X ≐ projectorReadout L Y := by
  ipra_congr (projectorReadout (var 0) (var 1) : PTm 2)
    with [.eqRefl L, h] using [subst_projectorReadout]

private theorem subst_rationalUnitInvariant {k r : ℕ} (σ : Fin k → PTm r)
    (L Y : PTm k) :
    (rationalUnitInvariant L Y).subst σ =
      rationalUnitInvariant (Syn.subst σ L) (Syn.subst σ Y) := by
  simp only [rationalUnitInvariant, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
    subst_lt, Gcd.subst_gcd, subst_rationalEq, subst_entry, subst_rem_local,
    PTm.subst_mul, subst_one_local, Syn.subst_var, Syn.up_zero, Syn.up_succ,
    Syn.subst_shift, Syn.shift_subst]

private theorem one_le_of_ne_zero {r : PTm n} (hne : Γ ⊢[PRAAx] neg (r ≐ zero)) :
    Γ ⊢[PRAAx] le one r := by
  refine .orE (le_total one r) Prf.hyp0 ?_
  refine .orE (eq_or_ne r one) (le_congr (.eqRefl one) Prf.hyp0.eqSymm (le_refl one)) ?_
  have hlt' : neg (r ≐ one) :: le r one :: Γ ⊢[PRAAx] lt r one :=
    Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0
  have hle0 : neg (r ≐ one) :: le r one :: Γ ⊢[PRAAx] le r zero :=
    Order.le_of_lt_succ (b := zero) hlt'
  exact .botE _ (hne.wk.wk.impE (le_antisymm hle0 (zero_le r)))

private theorem natCode_zero_eq_scalarZero :
    Γ ⊢[PRAAx] (natCode zero : PTm n) ≐ RationalGaussianEmbedding.scalarZero :=
  .eqRefl _

private theorem recode_id_of_wellFormed {a : PTm n} (hw : Γ ⊢[PRAAx] wellFormed a) :
    Γ ⊢[PRAAx] RationalArithmetic.recode a ≐ a :=
  normalize_fixed_point a hw

private theorem recode_natCode_id (m : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.recode (natCode m) ≐ natCode m := by
  exact normalize_idempotent (ZT.ofNat m) one (le_refl one)

private theorem recode_multiply_id (a b : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.recode (multiply a b) ≐ multiply a b :=
  recode_id_of_wellFormed (multiply_guard a b)

private theorem recode_add_id (a b : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.recode (add a b) ≐ add a b :=
  recode_id_of_wellFormed (add_guard a b)

private theorem recode_projectorReadout_id (L X : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.recode (projectorReadout L X) ≐ projectorReadout L X :=
  recode_multiply_id _ _

private theorem recode_of_rationalEq_zero {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq a (natCode zero)) :
    Γ ⊢[PRAAx] RationalArithmetic.recode a ≐ natCode zero :=
  (RationalGaussianEmbedding.scalar_recode_equal a (natCode zero) h).eqTrans (recode_natCode_id zero)

private theorem multiply_add_right_local (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply (add a b) c ≐ add (multiply a c) (multiply b c) :=
  (multiply_commutative (add a b) c).eqTrans
    ((multiply_add c a b).eqTrans
      (add_congr (multiply_commutative c a) (multiply_commutative c b)))

private theorem add_subtract_cancel (a b : PTm n) :
    Γ ⊢[PRAAx] subtract (add a b) (add a b) ≐ natCode zero :=
  subtract_self (add a b)

private theorem rationalScale_zero_vec (L X : PTm n) :
    Γ ⊢[PRAAx] rationalScale L (natCode zero) X ≐ rationalZero L := by
  refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalScale, subst_natCode, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  have h1 := rational_scale_at (S L) (natCode zero) (S X) c hc
  exact h1.eqTrans ((RationalDivision.multiply_zero_left (entry (S X) c)).eqTrans
    (rational_zero_at (S L) c hc).eqSymm)

private theorem rationalScale_mul_scale (L α β X : PTm n) :
    Γ ⊢[PRAAx] rationalScale L α (rationalScale L β X) ≐
      rationalScale L (multiply α β) X := by
  refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalScale, subst_multiply]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  have h1 := rational_scale_at (S L) (S α) (rationalScale (S L) (S β) (S X)) c hc
  have h2 := multiply_congr (.eqRefl (S α)) (rational_scale_at (S L) (S β) (S X) c hc)
  have h3 := (multiply_associative (Γ := lt c (S L) :: Γ.map Fm.shift) (S α) (S β) (entry (S X) c)).eqSymm
  have h4 := (rational_scale_at (S L) (multiply (S α) (S β)) (S X) c hc).eqSymm
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

private theorem rationalAdd_scale_mul (L α β X : PTm n) :
    Γ ⊢[PRAAx] rationalAdd L (rationalScale L α X) (rationalScale L β X) ≐
      rationalScale L (add α β) X := by
  refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalAdd, subst_rationalScale, subst_add]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  have h1 := rational_add_at (S L) (rationalScale (S L) (S α) (S X))
    (rationalScale (S L) (S β) (S X)) c hc
  have h2 := add_congr (rational_scale_at (S L) (S α) (S X) c hc)
    (rational_scale_at (S L) (S β) (S X) c hc)
  have h3 := (multiply_add_right_local (Γ := lt c (S L) :: Γ.map Fm.shift) (S α) (S β) (entry (S X) c)).eqSymm
  have h4 := (rational_scale_at (S L) (add (S α) (S β)) (S X) c hc).eqSymm
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

private theorem cyclic_product_add_left (L X Y Z : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalAdd L X Y) Z ≐
      rationalAdd L (rationalProduct (cyclicTensor L) L X Z)
        (rationalProduct (cyclicTensor L) L Y Z) := by
  have hc1 := cyclic_product_comm (Γ := Γ) L (rationalAdd L X Y) Z
  have hadd := rational_product_add_right (Γ := Γ) (cyclicTensor L) L Z X Y
  have hcr : Γ ⊢[PRAAx]
      rationalAdd L (rationalProduct (cyclicTensor L) L Z X)
        (rationalProduct (cyclicTensor L) L Z Y) ≐
      rationalAdd L (rationalProduct (cyclicTensor L) L X Z)
        (rationalProduct (cyclicTensor L) L Y Z) := by
    ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl L, cyclic_product_comm L Z X, cyclic_product_comm L Z Y]
      using [subst_rationalAdd]
  exact hc1.eqTrans (hadd.eqTrans hcr)

private theorem rationalAdd_congr_left {L X X' Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ X') :
    Γ ⊢[PRAAx] rationalAdd L X Y ≐ rationalAdd L X' Y := by
  ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl L, h, .eqRefl Y] using [subst_rationalAdd]

private theorem rationalAdd_congr_right {L X Y Y' : PTm n} (h : Γ ⊢[PRAAx] Y ≐ Y') :
    Γ ⊢[PRAAx] rationalAdd L X Y ≐ rationalAdd L X Y' := by
  ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl L, .eqRefl X, h] using [subst_rationalAdd]

private theorem cyclic_product_zero_left (L Y : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalZero L) Y ≐ rationalZero L :=
  (cyclic_product_comm L (rationalZero L) Y).eqTrans (rational_product_zero_right _ _ _)

private theorem rational_sum_nonneg (A : PTm 2) {N x : PTm n}
    (hnonneg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (natCode zero) (term A (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (RationalFiniteSum.sum A N x) := by
  have hsum0 : Γ ⊢[PRAAx] RationalFiniteSum.sum (natCode zero : PTm 2) N x ≐ natCode zero := by
    ipra_induct N using [subst_natCode, RationalFiniteSum.subst_sum]
    · exact sum_zero_natCode _ _
    · ipra_step [ih] using [subst_natCode, RationalFiniteSum.subst_sum]
      ipra_scope k sh Δ shifting [x]
      refine (RationalFiniteSum.sum_succ (natCode zero : PTm 2) k x').eqTrans ?_
      have ht : Δ ⊢[PRAAx] term (natCode zero : PTm 2) k x' ≐ natCode zero := by
        unfold term
        have hnc : inst2 (natCode zero : PTm 2) k x' = natCode zero := by
          simp [inst2, natCode, subst_normalize, ZT.subst_ofNat, PTm.subst_zero]
        rw [hnc]
        exact .eqRefl _
      refine (add_congr ih ht).eqTrans ?_
      exact (natCode_add zero zero).eqTrans (natCode_congr (add_zero zero))
  have hmono : Γ ⊢[PRAAx]
      rationalLE (RationalFiniteSum.sum (natCode zero : PTm 2) N x) (RationalFiniteSum.sum A N x) := by
    let nonnegTermsAll (N₀ x₀ : PTm n) : Fm PTm n :=
      Fm.all (lt (var 0) (Syn.shift N₀) ⟶ rationalLE (natCode zero) (term A (var 0) (Syn.shift x₀)))
    have hsubst : ∀ {k : ℕ} (σ : Fin n → PTm k) (N₀ x₀ : PTm n),
        (nonnegTermsAll N₀ x₀).subst σ =
          Fm.all (lt (var 0) (Syn.shift (Syn.subst σ N₀)) ⟶
            rationalLE (natCode zero) (term A (var 0) (Syn.shift (Syn.subst σ x₀)))) := by
      intro k σ N₀ x₀
      simp only [nonnegTermsAll, Fm.subst_all, Fm.subst_imp, subst_lt, subst_rationalLE_local,
        RationalFiniteSum.subst_term, subst_natCode, PTm.subst_zero,
        Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]
    have hnn_all : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
          rationalLE (natCode zero) (term A (var 0) (Syn.shift (Syn.shift x)))) := by
      have hs : Γ.map Fm.shift ⊢[PRAAx] (nonnegTermsAll N x).subst (fun i => var i.succ) := hnonneg.shift
      rw [hsubst] at hs
      exact Prf.wk hs
    refine RationalFiniteSum.sum_monotone (natCode zero : PTm 2) A N x x ?_
    unfold RationalFiniteSum.termwiseLE
    ipra_enter [hi] using [subst_rationalLE_local, RationalFiniteSum.subst_term, subst_natCode]
    have ht : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        term (natCode zero : PTm 2) (var 0) (Syn.shift x) ≐ natCode zero := by
      have hnc : term (natCode zero : PTm 2) (var 0) (Syn.shift x) = natCode zero := by
        simp [term, inst2, natCode, subst_normalize, ZT.subst_ofNat, PTm.subst_zero]
      rw [hnc]
      exact .eqRefl _
    have h1 : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        lt (var 0) (Syn.shift N) ⟶ rationalLE (natCode zero) (term A (var 0) (Syn.shift x)) := by
      simpa only [Fm.subst_imp, subst_lt, subst_rationalLE_local, RationalFiniteSum.subst_term,
        subst_natCode, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        hnn_all.allE (var 0)
    exact RationalArgmin.rationalLE_congr ht.eqSymm (.eqRefl _) (h1.impE hi)
  exact RationalArgmin.rationalLE_congr hsum0 (.eqRefl _) hmono

/-! ## Section A — Scalar extraction, linearity, conjugation, and rational zero-squares -/

/-- Squared rational summand `A^2`. -/
def squareBody (A : PTm 2) : PTm 2 :=
  multiply A A

private theorem inst2_squareBody (A : PTm 2) (i x : PTm n) :
    inst2 (squareBody A) i x = multiply (inst2 A i x) (inst2 A i x) := by
  simp [squareBody, inst2, subst_multiply]

/-- Cancel the common projector factor `E_L` between two scaled multiples of `E_L`. -/
theorem projector_scale_cancel {L α β : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] rationalScale L α (rationalProjector L) ≐
      rationalScale L β (rationalProjector L)) :
    Γ ⊢[PRAAx] RationalArithmetic.recode α ≐ RationalArithmetic.recode β :=
  (projectorReadout_of_scale hL).eqSymm.eqTrans
    ((divide_congr (entry_congr h (.eqRefl zero)) (.eqRefl _)).eqTrans
      (projectorReadout_of_scale hL))

/-- If `E_L * X ≐ α · E_L`, then `projectorReadout L X ≐ recode α`. -/
theorem projectorReadout_of_proj_eq {L X α : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L) X ≐
      rationalScale L α (rationalProjector L)) :
    Γ ⊢[PRAAx] projectorReadout L X ≐ RationalArithmetic.recode α := by
  unfold projectorReadout
  have h0 : Γ ⊢[PRAAx]
      entry (rationalProduct (cyclicTensor L) L X (rationalProjector L)) zero ≐
      entry (rationalScale L α (rationalProjector L)) zero :=
    entry_congr ((cyclic_product_comm L X (rationalProjector L)).eqTrans h) (.eqRefl zero)
  exact (divide_congr h0 (.eqRefl _)).eqTrans (projectorReadout_of_scale hL)

/-- `projectorReadout L (rationalZero L) ≐ natCode zero`. -/
theorem projectorReadout_zero {L : PTm n} (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] projectorReadout L (rationalZero L) ≐ natCode zero :=
  (projectorReadout_of_proj_eq hL
    ((rational_product_zero_right (cyclicTensor L) L (rationalProjector L)).eqTrans
      (rationalScale_zero_vec L (rationalProjector L)).eqSymm)).eqTrans
    (recode_natCode_id zero)

/-- Additivity of `projectorReadout L`. -/
theorem projectorReadout_add {L X Y : PTm n} (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] projectorReadout L (rationalAdd L X Y) ≐
      add (projectorReadout L X) (projectorReadout L Y) := by
  unfold projectorReadout
  have hprod : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalAdd L X Y) (rationalProjector L) ≐
      rationalAdd L
        (rationalProduct (cyclicTensor L) L X (rationalProjector L))
        (rationalProduct (cyclicTensor L) L Y (rationalProjector L)) :=
    cyclic_product_add_left L X Y (rationalProjector L)
  have hent := (entry_congr hprod (.eqRefl zero)).eqTrans
    (rational_add_at L _ _ zero hL)
  exact (divide_congr hent (.eqRefl _)).eqTrans
    (multiply_add_right_local _ _ (reciprocal (entry (rationalProjector L) zero)))

/-- Homogeneity of `projectorReadout L`. -/
theorem projectorReadout_scale {L α X : PTm n} (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] projectorReadout L (rationalScale L α X) ≐
      multiply α (projectorReadout L X) := by
  unfold projectorReadout
  have hprod := cyclic_product_scale_left (Γ := Γ) L α X (rationalProjector L)
  have hent := (entry_congr hprod (.eqRefl zero)).eqTrans
    (rational_scale_at L α _ zero hL)
  exact (divide_congr hent (.eqRefl _)).eqTrans
    (multiply_associative α _ (reciprocal (entry (rationalProjector L) zero)))

/-- Helper: cyclic conjugation leaves `E_L * Y` invariant on the left for every `L ≥ 1`
and every `rationalUnitInvariant L Y`. -/
private theorem projector_mul_conjugate_unitInvariant_ge_two {L Y : PTm n}
    (h2 : Γ ⊢[PRAAx] le two L) (hL : Γ ⊢[PRAAx] le one L)
    (hinv : Γ ⊢[PRAAx] rationalUnitInvariant L Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L) (cyclicConjugate L Y) ≐
      rationalProduct (cyclicTensor L) L (rationalProjector L) Y := by
  have hc1 : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalProjector L) (cyclicConjugate L Y) ≐
      rationalProduct (cyclicTensor L) L
        (cyclicConjugate L (rationalProjector L)) (cyclicConjugate L Y) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl L, (rationalProjector_conjugate L).eqSymm, .eqRefl _]
      using [subst_rationalProduct, subst_cyclicTensor]
  have hc2 := (cyclic_conjugate_product (rationalProjector L) Y h2).eqSymm
  have hc3 := projector_unit_invariant_conjugate hL hinv
  exact hc1.eqTrans (hc2.eqTrans hc3)

/-- Helper: cyclic conjugation leaves `E_L * Y` invariant on the left for every `L ≥ 1`
and every `rationalUnitInvariant L Y`. -/
private theorem projector_mul_conjugate_unitInvariant {L Y : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hinv : Γ ⊢[PRAAx] rationalUnitInvariant L Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L) (cyclicConjugate L Y) ≐
      rationalProduct (cyclicTensor L) L (rationalProjector L) Y := by
  refine .orE (le_total two L) ?_ ?_
  · exact projector_mul_conjugate_unitInvariant_ge_two Prf.hyp0 hL.wk hinv.wk
  · refine .orE (eq_or_ne L two) ?_ ?_
    · exact projector_mul_conjugate_unitInvariant_ge_two
        (le_congr (.eqRefl two) Prf.hyp0.eqSymm (le_refl two)) hL.wk.wk hinv.wk.wk
    · let Δ1 := neg (L ≐ two) :: le L two :: Γ
      have hL1 : Δ1 ⊢[PRAAx] le one L := hL.wk.wk
      have hlt2 : Δ1 ⊢[PRAAx] lt L two := Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0
      have hEq1 : Δ1 ⊢[PRAAx] L ≐ one :=
        le_antisymm (Order.le_of_lt_succ (b := one) hlt2) hL1
      have hp1 := rationalProjector_period_one hEq1
      have hcL : Δ1 ⊢[PRAAx]
          rationalProduct (cyclicTensor L) L (rationalProjector L) (cyclicConjugate L Y) ≐
          rationalProduct (cyclicTensor L) L (rationalBasis L zero) (cyclicConjugate L Y) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L, hp1, .eqRefl _] using [subst_rationalProduct, subst_cyclicTensor]
      have hcR : Δ1 ⊢[PRAAx]
          rationalProduct (cyclicTensor L) L (rationalProjector L) Y ≐
          rationalProduct (cyclicTensor L) L (rationalBasis L zero) Y := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L, hp1, .eqRefl _] using [subst_rationalProduct, subst_cyclicTensor]
      have hmid : Δ1 ⊢[PRAAx]
          rationalProduct (cyclicTensor L) L (rationalBasis L zero) (cyclicConjugate L Y) ≐
          rationalProduct (cyclicTensor L) L (rationalBasis L zero) Y := by
        refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
        ipra_enter [hc] with [hEq1, hL1] using [subst_rationalProduct, subst_cyclicTensor, subst_rationalBasis, subst_cyclicConjugate]
        let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
        let c : PTm (n + 1) := var 0
        let Δc := lt c (S L) :: Δ1.map Fm.shift
        have hc0 : Δc ⊢[PRAAx] c ≐ zero :=
          le_antisymm (Order.le_of_lt_succ (b := zero) (le_congr (.eqRefl _) hEq1 hc)) (zero_le c)
        have h0L : Δc ⊢[PRAAx] lt zero (S L) := Order.zero_lt_of_eq_succ (pos_of_one_le hL1)
        have hrot1 := cyclic_basis_rotation (S L) zero (cyclicConjugate (S L) (S Y)) c h0L hc
        have hrot2 := cyclic_basis_rotation (S L) zero (S Y) c h0L hc
        have hrem_c : Δc ⊢[PRAAx] rem c (S L) ≐ c := by
          have hdm := div_mod_unique_at (pos_of_one_le hL1)
            ((zero_add c).eqSymm.eqTrans (congrAdd (mul_zero (S L)).eqSymm (.eqRefl c)))
            hc
          exact hdm.andE₂
        have hzadd : Δc ⊢[PRAAx] rem (zero + c) (S L) ≐ c :=
          (congrAp2 remF (zero_add c) (.eqRefl _)).eqTrans hrem_c
        have hl : Δc ⊢[PRAAx]
            entry (rationalProduct (cyclicTensor (S L)) (S L) (rationalBasis (S L) zero)
              (cyclicConjugate (S L) (S Y))) c ≐
            RationalArithmetic.recode (entry (cyclicConjugate (S L) (S Y)) c) :=
          (entry_congr (.eqRefl _) hzadd.eqSymm).eqTrans hrot1
        have hr : Δc ⊢[PRAAx]
            entry (rationalProduct (cyclicTensor (S L)) (S L) (rationalBasis (S L) zero) (S Y)) c ≐
            RationalArithmetic.recode (entry (S Y) c) :=
          (entry_congr (.eqRefl _) hzadd.eqSymm).eqTrans hrot2
        have hmod0 : Δc ⊢[PRAAx] modSub (S L) zero zero ≐ zero := by
          unfold modSub
          have h1 : Δc ⊢[PRAAx] zero + monus (S L) (rem zero (S L)) ≐ S L :=
            (zero_add _).eqTrans ((congrMonus (.eqRefl (S L)) (rem_zero (S L))).eqTrans (monus_zero _))
          have hrem_self : Δc ⊢[PRAAx] rem (S L) (S L) ≐ zero := by
            have hdm := div_mod_unique_at (pos_of_one_le hL1)
              ((add_zero (S L)).eqSymm.eqTrans
                (congrAdd (Common.mul_one_right (S L)).eqSymm (.eqRefl zero)))
              (Order.zero_lt_of_eq_succ (pos_of_one_le hL1))
            exact hdm.andE₂
          exact (congrAp2 remF h1 (.eqRefl _)).eqTrans hrem_self
        have hm0 : Δc ⊢[PRAAx] modSub (S L) zero c ≐ c :=
          (by ipra_congr_app modSub [.eqRefl (S L), .eqRefl zero, hc0] using [subst_modSub] :
            Δc ⊢[PRAAx] modSub (S L) zero c ≐ modSub (S L) zero zero).eqTrans
            (hmod0.eqTrans hc0.eqSymm)
        have heq_ent : Δc ⊢[PRAAx] entry (cyclicConjugate (S L) (S Y)) c ≐
            RationalArithmetic.recode (entry (S Y) c) :=
          (cyclic_conjugate_at (S L) (S Y) c hc).eqTrans
            (recode_congr_local (entry_congr (.eqRefl (S Y)) hm0))
        exact hl.eqTrans ((recode_congr_local heq_ent).eqTrans
          ((recode_id_of_wellFormed (RationalArithmetic.recode_guard _)).eqTrans hr.eqSymm))
      exact hcL.eqTrans (hmid.eqTrans hcR.eqSymm)

/-- Cyclic conjugation preserves `projectorReadout L` on `rationalUnitInvariant` vectors. -/
theorem projectorReadout_conjugate_unitInvariant {L Y : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hinv : Γ ⊢[PRAAx] rationalUnitInvariant L Y) :
    Γ ⊢[PRAAx] projectorReadout L (cyclicConjugate L Y) ≐ projectorReadout L Y :=
  (projectorReadout_of_proj_eq hL
    ((projector_mul_conjugate_unitInvariant hL hinv).eqTrans
      (projector_unit_invariant_readout_left hL hinv))).eqTrans
    (recode_projectorReadout_id L Y)

/-- Exact projected pairing of two `rationalUnitInvariant` vectors modulo `E_L`. -/
theorem projector_unitInvariant_pairing {L X Y : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hX : Γ ⊢[PRAAx] rationalUnitInvariant L X)
    (hY : Γ ⊢[PRAAx] rationalUnitInvariant L Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (rationalProduct (cyclicTensor L) L X (cyclicConjugate L Y)) ≐
      rationalScale L (multiply (projectorReadout L X) (projectorReadout L Y))
        (rationalProjector L) := by
  have h1 := (cyclic_product_assoc (Γ := Γ) L (rationalProjector L) X (cyclicConjugate L Y)).eqSymm
  have h2 : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L
        (rationalProduct (cyclicTensor L) L (rationalProjector L) X) (cyclicConjugate L Y) ≐
      rationalProduct (cyclicTensor L) L
        (rationalScale L (projectorReadout L X) (rationalProjector L)) (cyclicConjugate L Y) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl L, projector_unit_invariant_readout_left hL hX, .eqRefl _]
      using [subst_rationalProduct, subst_cyclicTensor]
  have h3 := cyclic_product_scale_left (Γ := Γ) L (projectorReadout L X) (rationalProjector L) (cyclicConjugate L Y)
  have h4 : Γ ⊢[PRAAx]
      rationalScale L (projectorReadout L X)
        (rationalProduct (cyclicTensor L) L (rationalProjector L) (cyclicConjugate L Y)) ≐
      rationalScale L (projectorReadout L X)
        (rationalScale L (projectorReadout L Y) (rationalProjector L)) := by
    ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl L, .eqRefl _,
        (projector_mul_conjugate_unitInvariant hL hY).eqTrans
          (projector_unit_invariant_readout_left hL hY)]
      using [subst_rationalScale]
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans (rationalScale_mul_scale L _ _ _))))

/-- Scalar readout of the cyclic pairing of two `rationalUnitInvariant` vectors. -/
theorem projectorReadout_unitInvariant_pairing {L X Y : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hX : Γ ⊢[PRAAx] rationalUnitInvariant L X)
    (hY : Γ ⊢[PRAAx] rationalUnitInvariant L Y) :
    Γ ⊢[PRAAx] projectorReadout L
        (rationalProduct (cyclicTensor L) L X (cyclicConjugate L Y)) ≐
      multiply (projectorReadout L X) (projectorReadout L Y) :=
  (projectorReadout_of_proj_eq hL (projector_unitInvariant_pairing hL hX hY)).eqTrans
    (recode_multiply_id _ _)

private theorem square_nonneg (a : PTm n) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (multiply a a) := by
  have hd_pos := positive_product (denominator_positive (Γ := Γ) a) (denominator_positive a)
  apply RationalArithmetic.order_of_representations (natCode zero) (multiply a a)
    (ZT.ofNat zero) (numeratorOf a * numeratorOf a) one (denominatorOf a * denominatorOf a)
    (natCode_represents zero) (multiply_value a a) (le_refl one) hd_pos
  let p := (numeratorOf a).pos
  let q := (numeratorOf a).neg
  refine .orE (le_total q p) ?_ ?_
  · let Δ1 := le q p :: Γ
    have hqp : Δ1 ⊢[PRAAx] le q p := Prf.hyp0
    let r := monus p q
    have hp_eq : Δ1 ⊢[PRAAx] p ≐ q + r := eq_add_of_le hqp
    refine zle_of_toZ (r * r) ?_
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, one, Q.mk_succ, Q.mk_zero, Q.mk_mul,
      map_add, map_one, map_zero, map_mul]
    have hpz := natEq hp_eq
    simp only [Q.mk_add, map_add] at hpz
    simp only [ZT.toZ, p, q] at hpz ⊢
    rw [hpz]
    ring
  · let Δ2 := le p q :: Γ
    have hpq : Δ2 ⊢[PRAAx] le p q := Prf.hyp0
    let r := monus q p
    have hq_eq : Δ2 ⊢[PRAAx] q ≐ p + r := eq_add_of_le hpq
    refine zle_of_toZ (r * r) ?_
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, one, Q.mk_succ, Q.mk_zero, Q.mk_mul,
      map_add, map_one, map_zero, map_mul]
    have hqz := natEq hq_eq
    simp only [Q.mk_add, map_add] at hqz
    simp only [ZT.toZ, p, q] at hqz ⊢
    rw [hqz]
    ring

private theorem nat_mul_cancel_right_pos {a b c : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] a * c ≐ b * c) :
    Γ ⊢[PRAAx] a ≐ b := by
  have h' : Γ ⊢[PRAAx] c * a ≐ c * b :=
    (mul_comm c a).eqTrans (h.eqTrans (mul_comm b c))
  refine .orE (eq_or_ne a b) Prf.hyp0 ?_
  refine .orE (le_total a b) ?_ ?_
  · have hlt : (le a b) :: (neg (a ≐ b)) :: Γ ⊢[PRAAx] lt a b :=
      Order.lt_of_le_of_ne Prf.hyp0 Prf.hyp1
    exact lt_irrefl _ _ (le_congr (congrSucc h'.wk.wk) (.eqRefl _)
      (Order.mul_lt_mul_left hc.wk.wk hlt))
  · have hlt : (le b a) :: (neg (a ≐ b)) :: Γ ⊢[PRAAx] lt b a :=
      Order.lt_of_le_of_ne Prf.hyp0 (.impI (Prf.hyp2.impE Prf.hyp0.eqSymm))
    exact lt_irrefl _ _ (le_congr (congrSucc h'.wk.wk.eqSymm) (.eqRefl _)
      (Order.mul_lt_mul_left hc.wk.wk hlt))

private theorem numeratorOf_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf a) (numeratorOf b) := by
  apply ZT.derive
  have hp : Γ ⊢[PRAAx] (numeratorOf a).pos ≐ (numeratorOf b).pos := congrFst (congrFst h)
  have hq : Γ ⊢[PRAAx] (numeratorOf a).neg ≐ (numeratorOf b).neg := congrSnd (congrFst h)
  simp only [ZT.toZ, natEq hp, natEq hq]

private theorem nonneg_num_of_rationalLE_zero {a : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE (natCode zero) a) :
    Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos := by
  have h0_den : Γ ⊢[PRAAx] denominatorOf (natCode zero) ≐ one :=
    natCode_zero_den (Γ := Γ)
  have h0_num_eq : Γ ⊢[PRAAx] (numeratorOf (natCode zero)).pos ≐ (numeratorOf (natCode zero)).neg := by
    apply ZT.ofNat_inj; apply ZT.derive
    have hr := ZT.toZ_eq (natCode_zero_num (Γ := Γ))
    simp only [ZT.ofNat, ZT.toZ, Q.mk_zero, map_zero, sub_self, sub_zero] at hr ⊢
    exact sub_eq_zero.mp hr
  have hl : Γ ⊢[PRAAx] RationalArgmin.left (natCode zero) a ≐
      (numeratorOf a).neg + (numeratorOf (natCode zero)).neg * denominatorOf a := by
    unfold RationalArgmin.left
    exact (congrAdd (congrMul h0_num_eq (.eqRefl _))
      ((congrMul (.eqRefl _) h0_den).eqTrans (Common.mul_one_right _))).eqTrans (add_comm _ _)
  have hr : Γ ⊢[PRAAx] RationalArgmin.left a (natCode zero) ≐
      (numeratorOf a).pos + (numeratorOf (natCode zero)).neg * denominatorOf a := by
    unfold RationalArgmin.left
    exact congrAdd ((congrMul (.eqRefl _) h0_den).eqTrans (Common.mul_one_right _)) (.eqRefl _)
  exact le_of_add_le_add_right (le_congr hl hr ha)

private theorem add_nonneg_eq_zero {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE (natCode zero) a)
    (hb : Γ ⊢[PRAAx] rationalLE (natCode zero) b)
    (hsum : Γ ⊢[PRAAx] add a b ≐ natCode zero) :
    Γ ⊢[PRAAx] (RationalArithmetic.recode a ≐ natCode zero) ⋏
      (RationalArithmetic.recode b ≐ natCode zero) := by
  have h0_den : Γ ⊢[PRAAx] denominatorOf (natCode zero) ≐ one := natCode_zero_den (Γ := Γ)
  have h0_num_eq : Γ ⊢[PRAAx] (numeratorOf (natCode zero)).pos ≐ (numeratorOf (natCode zero)).neg := by
    apply ZT.ofNat_inj; apply ZT.derive
    have hr := ZT.toZ_eq (natCode_zero_num (Γ := Γ))
    simp only [ZT.ofNat, ZT.toZ, Q.mk_zero, map_zero, sub_self, sub_zero] at hr ⊢
    exact sub_eq_zero.mp hr
  have hna_nb_mul : Γ ⊢[PRAAx]
      ((numeratorOf a).pos * denominatorOf b + (numeratorOf b).pos * denominatorOf a) *
        denominatorOf (add a b) ≐
      ((numeratorOf a).neg * denominatorOf b + (numeratorOf b).neg * denominatorOf a) *
        denominatorOf (add a b) := by
    apply ZT.ofNat_inj; apply ZT.derive
    have hv := ZT.toZ_eq (add_value (Γ := Γ) a b)
    have hn := ZT.toZ_eq (numeratorOf_congr hsum)
    have hz := ZT.toZ_eq (natCode_zero_num (Γ := Γ))
    simp only [RationalArithmetic.addNumerator, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat] at hv
    rw [hn, hz] at hv
    simp only [ZT.ofNat, ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_zero,
      map_add, map_mul, map_zero, sub_zero] at hv ⊢
    linear_combination hv
  have hsum_nat : Γ ⊢[PRAAx]
      ((numeratorOf a).pos * denominatorOf b + (numeratorOf b).pos * denominatorOf a) ≐
      ((numeratorOf a).neg * denominatorOf b + (numeratorOf b).neg * denominatorOf a) :=
    nat_mul_cancel_right_pos (denominator_positive (add a b)) hna_nb_mul
  have hpa : Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos :=
    nonneg_num_of_rationalLE_zero ha
  have hpb : Γ ⊢[PRAAx] le (numeratorOf b).neg (numeratorOf b).pos :=
    nonneg_num_of_rationalLE_zero hb
  have hda : Γ ⊢[PRAAx] le one (denominatorOf a) := denominator_positive a
  have hdb : Γ ⊢[PRAAx] le one (denominatorOf b) := denominator_positive b
  have hle_a : Γ ⊢[PRAAx] le ((numeratorOf a).neg * denominatorOf b) ((numeratorOf a).pos * denominatorOf b) :=
    mul_le_mul_right (denominatorOf b) hpa
  have hle_b : Γ ⊢[PRAAx] le ((numeratorOf b).neg * denominatorOf a) ((numeratorOf b).pos * denominatorOf a) :=
    mul_le_mul_right (denominatorOf a) hpb
  have heq_a_mul : Γ ⊢[PRAAx] (numeratorOf a).pos * denominatorOf b ≐ (numeratorOf a).neg * denominatorOf b :=
    le_antisymm
      (le_of_add_le_add_right (c := (numeratorOf b).neg * denominatorOf a)
        (le_congr (.eqRefl _) hsum_nat
          (add_le_add_left ((numeratorOf a).pos * denominatorOf b) hle_b)))
      hle_a
  have heq_b_mul : Γ ⊢[PRAAx] (numeratorOf b).pos * denominatorOf a ≐ (numeratorOf b).neg * denominatorOf a :=
    le_antisymm
      (le_of_add_le_add_right (c := (numeratorOf a).neg * denominatorOf b)
        (le_congr (.eqRefl _) ((add_comm _ _).eqTrans (hsum_nat.eqTrans (add_comm _ _)))
          (add_le_add_left ((numeratorOf b).pos * denominatorOf a) hle_a)))
      hle_b
  have hpa_eq : Γ ⊢[PRAAx] (numeratorOf a).pos ≐ (numeratorOf a).neg :=
    nat_mul_cancel_right_pos hdb heq_a_mul
  have hpb_eq : Γ ⊢[PRAAx] (numeratorOf b).pos ≐ (numeratorOf b).neg :=
    nat_mul_cancel_right_pos hda heq_b_mul
  have heq_a : Γ ⊢[PRAAx] rationalEq a (natCode zero) := by
    unfold rationalEq RationalArgmin.left
    exact (congrAdd ((congrMul hpa_eq h0_den).eqTrans (Common.mul_one_right _)) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (congrAdd (congrMul h0_num_eq (.eqRefl _))
        ((congrMul (.eqRefl _) h0_den).eqTrans (Common.mul_one_right _))).eqSymm)
  have heq_b : Γ ⊢[PRAAx] rationalEq b (natCode zero) := by
    unfold rationalEq RationalArgmin.left
    exact (congrAdd ((congrMul hpb_eq h0_den).eqTrans (Common.mul_one_right _)) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (congrAdd (congrMul h0_num_eq (.eqRefl _))
        ((congrMul (.eqRefl _) h0_den).eqTrans (Common.mul_one_right _))).eqSymm)
  exact Prf.andI (recode_of_rationalEq_zero heq_a) (recode_of_rationalEq_zero heq_b)

private theorem square_eq_zero {a : PTm n} (h : Γ ⊢[PRAAx] multiply a a ≐ natCode zero) :
    Γ ⊢[PRAAx] RationalArithmetic.recode a ≐ natCode zero := by
  have h0_den : Γ ⊢[PRAAx] denominatorOf (natCode zero) ≐ one := natCode_zero_den (Γ := Γ)
  have h0_num_eq : Γ ⊢[PRAAx] (numeratorOf (natCode zero)).pos ≐ (numeratorOf (natCode zero)).neg := by
    apply ZT.ofNat_inj; apply ZT.derive
    have hr := ZT.toZ_eq (natCode_zero_num (Γ := Γ))
    simp only [ZT.ofNat, ZT.toZ, Q.mk_zero, map_zero, sub_self, sub_zero] at hr ⊢
    exact sub_eq_zero.mp hr
  have hsq_mul : Γ ⊢[PRAAx]
      (numeratorOf a * numeratorOf a).pos * denominatorOf (multiply a a) ≐
      (numeratorOf a * numeratorOf a).neg * denominatorOf (multiply a a) := by
    apply ZT.ofNat_inj; apply ZT.derive
    have hv := ZT.toZ_eq (multiply_value (Γ := Γ) a a)
    have hn := ZT.toZ_eq (numeratorOf_congr h)
    have hz := ZT.toZ_eq (natCode_zero_num (Γ := Γ))
    rw [ZT.toZ_mul (numeratorOf a * numeratorOf a), ZT.toZ_mul (numeratorOf (multiply a a))] at hv
    rw [hn, hz] at hv
    simp only [ZT.ofNat, ZT.toZ, Q.mk_mul, Q.mk_zero,
      map_mul, map_zero, sub_zero, MulZeroClass.zero_mul] at hv ⊢
    linear_combination hv
  have hsq_nat : Γ ⊢[PRAAx]
      (numeratorOf a * numeratorOf a).pos ≐ (numeratorOf a * numeratorOf a).neg :=
    nat_mul_cancel_right_pos (denominator_positive (multiply a a)) hsq_mul
  have hsq : Γ ⊢[PRAAx] ZT.eq (numeratorOf a * numeratorOf a) (ZT.ofNat zero) := by
    apply ZT.derive
    have he := natEq hsq_nat
    simp only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, he, sub_self]
  have hpq_eq : Γ ⊢[PRAAx] (numeratorOf a).pos ≐ (numeratorOf a).neg := by
    let p := (numeratorOf a).pos
    let q := (numeratorOf a).neg
    refine .orE (le_total q p) ?_ ?_
    · let Δ1 := le q p :: Γ
      let r := monus p q
      have hp_eq : Δ1 ⊢[PRAAx] p ≐ q + r := eq_add_of_le Prf.hyp0
      have hr2 : Δ1 ⊢[PRAAx] r * r ≐ zero := by
        apply ZT.ofNat_inj; apply ZT.derive
        have he := ZT.toZ_eq (Prf.wk (ψ := le q p) hsq)
        rw [ZT.toZ_mul, ZT.toZ_ofNat] at he
        rw [ZT.toZ_ofNat]
        have hpz := natEq hp_eq
        simp only [Q.mk_add, map_add] at hpz
        simp only [ZT.toZ, ZT.ofNat, Q.mk_mul, Q.mk_zero, map_mul, map_zero, p, q, Δ1] at he hpz ⊢
        rw [hpz] at he
        linear_combination he
      have hr0 : Δ1 ⊢[PRAAx] r ≐ zero := by
        refine .orE (eq_or_ne r zero) Prf.hyp0 ?_
        have hpos : (neg (r ≐ zero)) :: Δ1 ⊢[PRAAx] le one r := one_le_of_ne_zero Prf.hyp0
        have h1 : (neg (r ≐ zero)) :: Δ1 ⊢[PRAAx] le one (r * r) := positive_product hpos hpos
        exact lt_irrefl zero _ (le_congr (.eqRefl _) hr2.wk h1)
      exact hp_eq.eqTrans ((congrAdd (.eqRefl q) hr0).eqTrans (add_zero q))
    · let Δ2 := le p q :: Γ
      let r := monus q p
      have hq_eq : Δ2 ⊢[PRAAx] q ≐ p + r := eq_add_of_le Prf.hyp0
      have hr2 : Δ2 ⊢[PRAAx] r * r ≐ zero := by
        apply ZT.ofNat_inj; apply ZT.derive
        have he := ZT.toZ_eq (Prf.wk (ψ := le p q) hsq)
        rw [ZT.toZ_mul, ZT.toZ_ofNat] at he
        rw [ZT.toZ_ofNat]
        have hqz := natEq hq_eq
        simp only [Q.mk_add, map_add] at hqz
        simp only [ZT.toZ, ZT.ofNat, Q.mk_mul, Q.mk_zero, map_mul, map_zero, p, q, Δ2] at he hqz ⊢
        rw [hqz] at he
        linear_combination he
      have hr0 : Δ2 ⊢[PRAAx] r ≐ zero := by
        refine .orE (eq_or_ne r zero) Prf.hyp0 ?_
        have hpos : (neg (r ≐ zero)) :: Δ2 ⊢[PRAAx] le one r := one_le_of_ne_zero Prf.hyp0
        have h1 : (neg (r ≐ zero)) :: Δ2 ⊢[PRAAx] le one (r * r) := positive_product hpos hpos
        exact lt_irrefl zero _ (le_congr (.eqRefl _) hr2.wk h1)
      exact (hq_eq.eqTrans ((congrAdd (.eqRefl p) hr0).eqTrans (add_zero p))).eqSymm
  have hreq : Γ ⊢[PRAAx] rationalEq a (natCode zero) := by
    unfold rationalEq RationalArgmin.left
    exact (congrAdd ((congrMul hpq_eq h0_den).eqTrans (Common.mul_one_right _)) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (congrAdd (congrMul h0_num_eq (.eqRefl _))
        ((congrMul (.eqRefl _) h0_den).eqTrans (Common.mul_one_right _))).eqSymm)
  exact recode_of_rationalEq_zero hreq

/-- If a bounded rational sum of squares equals `0`, every individual term recodes to `0`. -/
theorem rational_sum_squares_zero_at (A : PTm 2) {N i x : PTm n}
    (hsum : Γ ⊢[PRAAx] RationalFiniteSum.sum (squareBody A) N x ≐ natCode zero)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] RationalArithmetic.recode (inst2 A i x) ≐ natCode zero := by
  have hall : Γ ⊢[PRAAx]
      RationalFiniteSum.sum (squareBody A) N x ≐ natCode zero ⟶
      lt i N ⟶ RationalArithmetic.recode (inst2 A i x) ≐ natCode zero := by
    ipra_induct N using [Fm.subst_imp, Fm.subst_eq, RationalFiniteSum.subst_sum,
      subst_natCode, subst_lt, RationalArithmetic.subst_recode, subst_inst2]
    · refine .impI (.impI ?_)
      exact lt_zero_absurd _ Prf.hyp0
    · ipra_step [ih] using [Fm.subst_imp, Fm.subst_eq, RationalFiniteSum.subst_sum,
        subst_natCode, subst_lt, RationalArithmetic.subst_recode, subst_inst2]
      ipra_scope k sh Δ0 shifting [i, x]
      refine .impI (.impI ?_)
      let Δ := lt i' (succ k) ::
        (RationalFiniteSum.sum (squareBody A) (succ k) x' ≐ natCode zero) :: Δ0
      have hlt : Δ ⊢[PRAAx] lt i' (succ k) := Prf.hyp0
      have hsum_k1 : Δ ⊢[PRAAx] RationalFiniteSum.sum (squareBody A) (succ k) x' ≐ natCode zero :=
        Prf.hyp (List.Mem.tail _ (List.Mem.head _))
      have hstep : Δ ⊢[PRAAx]
          add (RationalFiniteSum.sum (squareBody A) k x')
            (multiply (inst2 A k x') (inst2 A k x')) ≐ natCode zero :=
        (add_congr (.eqRefl _) (by rw [← inst2_squareBody]; exact .eqRefl _)).eqTrans
          ((RationalFiniteSum.sum_succ (squareBody A) k x').eqSymm.eqTrans hsum_k1)
      have hnn_pre : Δ ⊢[PRAAx] rationalLE (natCode zero)
          (RationalFiniteSum.sum (squareBody A) k x') := by
        refine rational_sum_nonneg (squareBody A) ?_
        ipra_enter [hj] using [subst_rationalLE_local, RationalFiniteSum.subst_term, subst_natCode]
        unfold term
        rw [inst2_squareBody]
        exact square_nonneg (inst2 A (var 0) (Syn.shift x'))
      have hnn_last : Δ ⊢[PRAAx] rationalLE (natCode zero)
          (multiply (inst2 A k x') (inst2 A k x')) := square_nonneg _
      have hboth := add_nonneg_eq_zero hnn_pre hnn_last hstep
      have hpre0 : Δ ⊢[PRAAx] RationalFiniteSum.sum (squareBody A) k x' ≐ natCode zero :=
        (normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _)).eqSymm.eqTrans hboth.andE₁
      have hlast0 : Δ ⊢[PRAAx] multiply (inst2 A k x') (inst2 A k x') ≐ natCode zero :=
        (recode_multiply_id _ _).eqSymm.eqTrans hboth.andE₂
      have hih' : Δ ⊢[PRAAx]
          RationalFiniteSum.sum (squareBody A) k x' ≐ natCode zero ⟶
          lt i' k ⟶ RationalArithmetic.recode (inst2 A i' x') ≐ natCode zero :=
        Prf.wk (ψ := lt i' (succ k))
          (Prf.wk (ψ := RationalFiniteSum.sum (squareBody A) (succ k) x' ≐ natCode zero) ih)
      refine .orE (eq_or_ne i' k) ?_ ?_
      · have heq : (i' ≐ k) :: Δ ⊢[PRAAx] inst2 A i' x' ≐ inst2 A k x' :=
          congrInst2 A Prf.hyp0 (.eqRefl x')
        have hrec : (i' ≐ k) :: Δ ⊢[PRAAx]
            RationalArithmetic.recode (inst2 A i' x') ≐
            RationalArithmetic.recode (inst2 A k x') :=
          recode_congr_local heq
        exact hrec.eqTrans (square_eq_zero hlast0.wk)
      · have hlt_k : (neg (i' ≐ k)) :: Δ ⊢[PRAAx] lt i' k :=
          Order.lt_of_le_of_ne (Order.le_of_lt_succ hlt.wk) Prf.hyp0
        exact (hih'.wk.impE hpre0.wk).impE hlt_k
  exact (hall.impE hsum).impE hi

/-! ## Section B — Unit-invariant vector sums, cyclic pairing readout, and order-independence -/

/-- Every vector `F(g, x)` for `g < N` is `rationalUnitInvariant L`. -/
def unitInvariantAll (F : PTm 2) (L N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalUnitInvariant (Syn.shift L) (inst2 F (var 0) (Syn.shift x)))

private theorem subst_unitInvariantAll {k r : ℕ} (σ : Fin k → PTm r)
    (F : PTm 2) (L N x : PTm k) :
    (unitInvariantAll F L N x).subst σ =
      unitInvariantAll F (Syn.subst σ L) (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [unitInvariantAll, Fm.subst_all, Fm.subst_imp, subst_lt,
    subst_inst2, subst_rationalUnitInvariant, Syn.subst_var, Syn.up_zero, Syn.up_succ,
    Syn.subst_shift, Syn.shift_subst]

private theorem unitInvariantAll_at {F : PTm 2} {L N g x : PTm n}
    (h : Γ ⊢[PRAAx] unitInvariantAll F L N x) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] rationalUnitInvariant L (inst2 F g x) := by
  unfold unitInvariantAll at h
  have h1 := h.allE g
  have h2 : Γ ⊢[PRAAx] lt g N ⟶ rationalUnitInvariant L (inst2 F g x) := by
    simpa only [Fm.subst_imp, subst_lt, subst_inst2, subst_rationalUnitInvariant,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_succ_id] using h1
  exact h2.impE hg

private theorem unitInvariant_at {L Y a w : PTm n}
    (h : Γ ⊢[PRAAx] rationalUnitInvariant L Y)
    (ha : Γ ⊢[PRAAx] lt a L) (hw : Γ ⊢[PRAAx] lt w L) (hg : Γ ⊢[PRAAx] gcd w L ≐ one) :
    Γ ⊢[PRAAx] rationalEq (entry Y (rem (w * a) L)) (entry Y a) := by
  have h1 : Γ ⊢[PRAAx] lt a L ⟶
      Fm.all (lt (var 0) (Syn.shift L) ⟶
        gcd (var 0) (Syn.shift L) ≐ one ⟶
        rationalEq (entry (Syn.shift Y) (rem (var 0 * Syn.shift a) (Syn.shift L)))
          (entry (Syn.shift Y) (Syn.shift a))) := by
    simpa only [rationalUnitInvariant, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
      subst_lt, Gcd.subst_gcd, subst_rationalEq, subst_entry, subst_rem_local,
      PTm.subst_mul, subst_one_local, Syn.subst_var, Syn.up_zero, Syn.up_succ,
      Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_shift, Syn.shift_subst, subst_inst_succ_id, subst_shift_inst_succ_id, subst_shift2_inst_succ_id] using h.allE a
  have h2 : Γ ⊢[PRAAx] lt w L ⟶ gcd w L ≐ one ⟶
      rationalEq (entry Y (rem (w * a) L)) (entry Y a) := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd, subst_rationalEq,
      subst_entry, subst_rem_local, PTm.subst_mul, subst_one_local,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_succ_id] using (h1.impE ha).allE w
  exact (h2.impE hw).impE hg

private theorem rationalUnitInvariant_congr {L X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y)
    (hX : Γ ⊢[PRAAx] rationalUnitInvariant L X) :
    Γ ⊢[PRAAx] rationalUnitInvariant L Y := by
  unfold rationalUnitInvariant
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let w : PTm (n + 2) := var 0
  let a : PTm (n + 2) := S2 (var 0)
  let L2 := S2 (S1 L); let X2 := S2 (S1 X); let Y2 := S2 (S1 Y)
  let Δ := (gcd w L2 ≐ one) :: lt w L2 :: (lt (var 0) (S1 L)).shift :: (Γ.map Fm.shift).map Fm.shift
  have hcop : Δ ⊢[PRAAx] gcd w L2 ≐ one := Prf.hyp0
  have hw : Δ ⊢[PRAAx] lt w L2 := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
  have ha : Δ ⊢[PRAAx] lt a L2 := by
    simpa only [Δ, a, L2, S2, S1, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) : Δ ⊢[PRAAx] _)
  have hXY : Δ ⊢[PRAAx] X2 ≐ Y2 := by
    simpa only [Δ, X2, Y2, S2, S1, Fm.shift, Fm.subst_eq, Syn.shift] using
      Prf.wk (ψ := gcd w L2 ≐ one) (Prf.wk (ψ := lt w L2)
        (Prf.wk (ψ := (lt (var 0) (S1 L)).shift) h.shift.shift))
  have hX2 : Δ ⊢[PRAAx] rationalUnitInvariant L2 X2 := by
    simpa only [Δ, L2, X2, S2, S1, Fm.shift, subst_rationalUnitInvariant, Syn.shift] using
      Prf.wk (ψ := gcd w L2 ≐ one) (Prf.wk (ψ := lt w L2)
        (Prf.wk (ψ := (lt (var 0) (S1 L)).shift) hX.shift.shift))
  exact rationalEq_trans (rationalEq_of_eq (entry_congr hXY.eqSymm (.eqRefl _)))
    (rationalEq_trans (unitInvariant_at hX2 ha hw hcop)
      (rationalEq_of_eq (entry_congr hXY (.eqRefl _))))

private theorem rationalZero_unitInvariant (L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] rationalUnitInvariant L (rationalZero L) := by
  unfold rationalUnitInvariant
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let w : PTm (n + 2) := var 0
  let a : PTm (n + 2) := S2 (var 0)
  let L2 : PTm (n + 2) := S2 (S1 L)
  let Δ := (gcd w L2 ≐ one) :: lt w L2 :: (lt (var 0) (S1 L)).shift :: (Γ.map Fm.shift).map Fm.shift
  have ha : Δ ⊢[PRAAx] lt a L2 := by
    simpa only [Δ, a, L2, S2, S1, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) : Δ ⊢[PRAAx] _)
  have hL2 : Δ ⊢[PRAAx] le one L2 := by
    simpa only [Δ, L2, S2, S1, Fm.shift, subst_le, subst_one_local, Syn.shift] using
      hL.shift.shift.wk.wk.wk
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (w * a) L2) L2 :=
    (div_mod_at (pos_of_one_le hL2)).andE₂
  have h1 := rational_zero_at L2 (rem (w * a) L2) hrem_lt
  have h2 := rational_zero_at L2 a ha
  simp only [Syn.shift, subst_rationalZero]
  exact rationalEq_of_eq (h1.eqTrans h2.eqSymm)

/-- `rationalUnitInvariant L` is closed under `rationalAdd L`. -/
theorem rationalAdd_unitInvariant {L X Y : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hX : Γ ⊢[PRAAx] rationalUnitInvariant L X)
    (hY : Γ ⊢[PRAAx] rationalUnitInvariant L Y) :
    Γ ⊢[PRAAx] rationalUnitInvariant L (rationalAdd L X Y) := by
  unfold rationalUnitInvariant
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let w : PTm (n + 2) := var 0
  let a : PTm (n + 2) := S2 (var 0)
  let L2 : PTm (n + 2) := S2 (S1 L)
  let X2 : PTm (n + 2) := S2 (S1 X)
  let Y2 : PTm (n + 2) := S2 (S1 Y)
  let Δ := (gcd w L2 ≐ one) :: lt w L2 :: (lt (var 0) (S1 L)).shift :: (Γ.map Fm.shift).map Fm.shift
  have hcop : Δ ⊢[PRAAx] gcd w L2 ≐ one := Prf.hyp0
  have hw : Δ ⊢[PRAAx] lt w L2 := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
  have ha : Δ ⊢[PRAAx] lt a L2 := by
    simpa only [Δ, a, L2, S2, S1, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) : Δ ⊢[PRAAx] _)
  have hL2 : Δ ⊢[PRAAx] le one L2 := by
    simpa only [Δ, L2, S2, S1, Fm.shift, subst_le, subst_one_local, Syn.shift] using
      hL.shift.shift.wk.wk.wk
  have hX2 : Δ ⊢[PRAAx] rationalUnitInvariant L2 X2 := by
    simpa only [Δ, L2, X2, S2, S1, Fm.shift, subst_rationalUnitInvariant, Syn.shift] using
      Prf.wk (ψ := gcd w L2 ≐ one) (Prf.wk (ψ := lt w L2)
        (Prf.wk (ψ := (lt (var 0) (S1 L)).shift) hX.shift.shift))
  have hY2 : Δ ⊢[PRAAx] rationalUnitInvariant L2 Y2 := by
    simpa only [Δ, L2, Y2, S2, S1, Fm.shift, subst_rationalUnitInvariant, Syn.shift] using
      Prf.wk (ψ := gcd w L2 ≐ one) (Prf.wk (ψ := lt w L2)
        (Prf.wk (ψ := (lt (var 0) (S1 L)).shift) hY.shift.shift))
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (w * a) L2) L2 := (div_mod_at (pos_of_one_le hL2)).andE₂
  have hl := rational_add_at L2 X2 Y2 (rem (w * a) L2) hrem_lt
  have hr := rational_add_at L2 X2 Y2 a ha
  have hmid := rationalEq_add_congr (unitInvariant_at hX2 ha hw hcop) (unitInvariant_at hY2 ha hw hcop)
  simp only [Syn.shift, subst_rationalAdd]
  exact rationalEq_trans (rationalEq_of_eq hl)
    (rationalEq_trans hmid (rationalEq_of_eq hr.eqSymm))

/-- `rationalUnitInvariant L` is closed under `rationalScale L`. -/
theorem rationalScale_unitInvariant {L α Y : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hY : Γ ⊢[PRAAx] rationalUnitInvariant L Y) :
    Γ ⊢[PRAAx] rationalUnitInvariant L (rationalScale L α Y) := by
  unfold rationalUnitInvariant
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let w : PTm (n + 2) := var 0
  let a : PTm (n + 2) := S2 (var 0)
  let L2 : PTm (n + 2) := S2 (S1 L)
  let α2 : PTm (n + 2) := S2 (S1 α)
  let Y2 : PTm (n + 2) := S2 (S1 Y)
  let Δ := (gcd w L2 ≐ one) :: lt w L2 :: (lt (var 0) (S1 L)).shift :: (Γ.map Fm.shift).map Fm.shift
  have hcop : Δ ⊢[PRAAx] gcd w L2 ≐ one := Prf.hyp0
  have hw : Δ ⊢[PRAAx] lt w L2 := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
  have ha : Δ ⊢[PRAAx] lt a L2 := by
    simpa only [Δ, a, L2, S2, S1, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) : Δ ⊢[PRAAx] _)
  have hL2 : Δ ⊢[PRAAx] le one L2 := by
    simpa only [Δ, L2, S2, S1, Fm.shift, subst_le, subst_one_local, Syn.shift] using
      hL.shift.shift.wk.wk.wk
  have hY2 : Δ ⊢[PRAAx] rationalUnitInvariant L2 Y2 := by
    simpa only [Δ, L2, Y2, S2, S1, Fm.shift, subst_rationalUnitInvariant, Syn.shift] using
      Prf.wk (ψ := gcd w L2 ≐ one) (Prf.wk (ψ := lt w L2)
        (Prf.wk (ψ := (lt (var 0) (S1 L)).shift) hY.shift.shift))
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (w * a) L2) L2 := (div_mod_at (pos_of_one_le hL2)).andE₂
  have hl := rational_scale_at L2 α2 Y2 (rem (w * a) L2) hrem_lt
  have hr := rational_scale_at L2 α2 Y2 a ha
  have hmid := rationalEq_scale_congr (α := α2) (unitInvariant_at hY2 ha hw hcop)
  simp only [Syn.shift, subst_rationalScale]
  exact rationalEq_trans (rationalEq_of_eq hl)
    (rationalEq_trans hmid (rationalEq_of_eq hr.eqSymm))

private theorem rationalVectorSum_unitInvariant_prefix (F : PTm 2) {L N k x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hinv : Γ ⊢[PRAAx] unitInvariantAll F L N x) :
    Γ ⊢[PRAAx] le k N ⟶ rationalUnitInvariant L (rationalVectorSum F L k x) := by
  -- Open outer quantifiers first so induction runs on a quantifier-free formula!
  refine .impI ?_
  unfold rationalUnitInvariant
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
  let w : PTm (n + 2) := var 0
  let a : PTm (n + 2) := S2 (var 0)
  let L2 := S2 (S1 L); let N2 := S2 (S1 N); let k2 := S2 (S1 k); let x2 := S2 (S1 x)
  let Δ := (gcd w L2 ≐ one) :: lt w L2 :: (lt (var 0) (S1 L)).shift ::
    ((le k N :: Γ).map Fm.shift).map Fm.shift
  have hcop : Δ ⊢[PRAAx] gcd w L2 ≐ one := Prf.hyp0
  have hw : Δ ⊢[PRAAx] lt w L2 := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
  have ha : Δ ⊢[PRAAx] lt a L2 := by
    simpa only [Δ, a, L2, S2, S1, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) : Δ ⊢[PRAAx] _)
  have hle_k : Δ ⊢[PRAAx] le k2 N2 := by
    simpa only [Δ, k2, N2, S2, S1, Fm.shift, subst_le, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) : Δ ⊢[PRAAx] _)
  have hL2 : Δ ⊢[PRAAx] le one L2 := by
    simpa only [Δ, L2, S2, S1, Fm.shift, subst_le, subst_one_local, Syn.shift] using
      (Prf.wk (ψ := le k N) hL).shift.shift.wk.wk.wk
  have hinv2 : Δ ⊢[PRAAx] unitInvariantAll F L2 N2 x2 := by
    simpa only [Δ, L2, N2, x2, S2, S1, Fm.shift, subst_unitInvariantAll, Syn.shift] using
      (Prf.wk (ψ := le k N) hinv).shift.shift.wk.wk.wk
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (w * a) L2) L2 := (div_mod_at (pos_of_one_le hL2)).andE₂
  have hstep : Δ ⊢[PRAAx] le k2 N2 ⟶
      rationalEq (entry (rationalVectorSum F L2 k2 x2) (rem (w * a) L2))
        (entry (rationalVectorSum F L2 k2 x2) a) := by
    ipra_induct k2 using [Fm.subst_imp, subst_le, subst_rationalEq, subst_entry,
      subst_rationalVectorSum, subst_rem_local, PTm.subst_mul]
    · refine .impI ?_
      have hz := rational_vector_sum_zero (Γ := le zero N2 :: Δ) F L2 x2
      have h1 := (entry_congr hz (.eqRefl _)).eqTrans (rational_zero_at L2 _ hrem_lt.wk)
      have h2 := (entry_congr hz (.eqRefl _)).eqTrans (rational_zero_at L2 _ ha.wk)
      exact rationalEq_of_eq (h1.eqTrans h2.eqSymm)
    · ipra_step [ih] with [hL2, hinv2, ha, hw, hrem_lt]
        using [Fm.subst_imp, subst_le, subst_rationalEq, subst_entry,
          subst_rationalVectorSum, subst_rem_local, PTm.subst_mul, subst_unitInvariantAll]
      ipra_scope j sh Δ0 shifting [L2]
      refine .impI ?_
      let N' := sh N2; let x' := sh x2; let w' := sh w; let a' := sh a
      let Δj := le (succ j) N' :: Δ0
      have hlt_j : Δj ⊢[PRAAx] lt j N' := Prf.hyp0
      have hle_j : Δj ⊢[PRAAx] le j N' := le_trans (le_succ_self j) hlt_j
      have hcop_j : Δj ⊢[PRAAx] gcd w' L2' ≐ one :=
        Prf.wk (ψ := le (succ j) N') (Prf.wk (ψ := _) (shift_gcd_one hcop))
      have hih' : Δj ⊢[PRAAx]
          rationalEq (entry (rationalVectorSum F L2' j x') (rem (w' * a') L2'))
            (entry (rationalVectorSum F L2' j x') a') :=
        (Prf.wk (ψ := le (succ j) N') ih).impE hle_j
      have hj_inv := unitInvariantAll_at (Prf.wk (ψ := le (succ j) N') hinv2) hlt_j
      have hj_eq := unitInvariant_at hj_inv (Prf.wk (ψ := le (succ j) N') ha)
        (Prf.wk (ψ := le (succ j) N') hw) hcop_j
      have hsucc := rational_vector_sum_succ (Γ := Δj) F L2' j x'
      have hl := (entry_congr hsucc (.eqRefl _)).eqTrans
        (rational_add_at L2' _ _ _ (Prf.wk (ψ := le (succ j) N') hrem_lt))
      have hr := (entry_congr hsucc (.eqRefl _)).eqTrans
        (rational_add_at L2' _ _ _ (Prf.wk (ψ := le (succ j) N') ha))
      exact rationalEq_trans (rationalEq_of_eq hl)
        (rationalEq_trans (rationalEq_add_congr hih' hj_eq) (rationalEq_of_eq hr.eqSymm))
  simp only [Syn.shift, subst_rationalVectorSum]
  exact hstep.impE hle_k

/-- A bounded vector sum of `rationalUnitInvariant L` vectors is `rationalUnitInvariant L`. -/
theorem rationalVectorSum_unitInvariant (F : PTm 2) {L N x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hinv : Γ ⊢[PRAAx] unitInvariantAll F L N x) :
    Γ ⊢[PRAAx] rationalUnitInvariant L (rationalVectorSum F L N x) :=
  (rationalVectorSum_unitInvariant_prefix F hL hinv).impE (le_refl N)

/-- Summand body reading `projectorReadout L (F(g, x))`. -/
def readoutBody (F : PTm 2) : PTm 2 :=
  projectorReadout (fstT (var 1)) (inst2 F (var 0) (sndT (var 1)))

private theorem readoutBody_at (F : PTm 2) (L x g : PTm n) :
    Γ ⊢[PRAAx] inst2 (readoutBody F) g (pairT L x) ≐ projectorReadout L (inst2 F g x) := by
  change Γ ⊢[PRAAx] Syn.subst ![g, pairT L x] (readoutBody F) ≐ _
  simp only [readoutBody, subst_projectorReadout, subst_fstT, subst_sndT, subst_inst2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (projectorReadout (var 0) (inst2 F (var 1) (var 2)) : PTm 3)
    with [fst_pair L x, .eqRefl g, snd_pair L x]
    using [subst_projectorReadout, subst_inst2]

/-- `projectorReadout L` commutes with bounded rational vector sums. -/
theorem projectorReadout_vectorSum (F : PTm 2) {L N x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] projectorReadout L (rationalVectorSum F L N x) ≐
      RationalFiniteSum.sum (readoutBody F) N (pairT L x) := by
  ipra_induct N using [subst_projectorReadout, subst_rationalVectorSum,
    RationalFiniteSum.subst_sum, subst_pairT]
  · have h1 : Γ ⊢[PRAAx] projectorReadout L (rationalVectorSum F L zero x) ≐
        projectorReadout L (rationalZero L) := by
      ipra_congr (projectorReadout (var 0) (var 1) : PTm 2)
        with [.eqRefl L, rational_vector_sum_zero F L x] using [subst_projectorReadout]
    exact h1.eqTrans ((projectorReadout_zero hL).eqTrans
      (sum_zero_natCode (readoutBody F) (pairT L x)).eqSymm)
  · ipra_step [ih] with [hL] using [subst_projectorReadout, subst_rationalVectorSum,
      RationalFiniteSum.subst_sum, subst_pairT]
    ipra_scope k sh Δ shifting [L]
    let x' := sh x
    have h1 : Δ ⊢[PRAAx] projectorReadout L' (rationalVectorSum F L' (succ k) x') ≐
        projectorReadout L' (rationalAdd L' (rationalVectorSum F L' k x') (inst2 F k x')) := by
      ipra_congr (projectorReadout (var 0) (var 1) : PTm 2)
        with [.eqRefl L', rational_vector_sum_succ F L' k x'] using [subst_projectorReadout]
    have h2 := projectorReadout_add (X := rationalVectorSum F L' k x') (Y := inst2 F k x') hL
    have h3 := add_congr ih (readoutBody_at F L' x' k).eqSymm
    have h4 := (RationalFiniteSum.sum_succ (Γ := Δ) (readoutBody F) k (pairT L' x')).eqSymm
    exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

/-- Summand body for the cyclic pairing vector `F₁(g, x₁) * conj(F₂(g, x₂))`. -/
def cyclicPairingBody (F₁ F₂ : PTm 2) : PTm 2 :=
  let L := fstT (var 1)
  let x₁ := fstT (sndT (var 1))
  let x₂ := sndT (sndT (var 1))
  rationalProduct (cyclicTensor L) L (inst2 F₁ (var 0) x₁)
    (cyclicConjugate L (inst2 F₂ (var 0) x₂))

/-- Bounded sum of cyclic pairing vectors over `g < N`. -/
def cyclicPairingSum (F₁ F₂ : PTm 2) (L N x₁ x₂ : PTm n) : PTm n :=
  rationalVectorSum (cyclicPairingBody F₁ F₂) L N (pairT L (pairT x₁ x₂))

ipra_subst cyclicPairingSum [subst_rationalVectorSum, subst_pairT]

/-- Summand body for the product of scalar projector readouts. -/
def readoutGramBody (F₁ F₂ : PTm 2) : PTm 2 :=
  let L := fstT (var 1)
  let x₁ := fstT (sndT (var 1))
  let x₂ := sndT (sndT (var 1))
  multiply (projectorReadout L (inst2 F₁ (var 0) x₁))
    (projectorReadout L (inst2 F₂ (var 0) x₂))

/-- Bounded rational sum of paired scalar projector readouts over `g < N`. -/
def readoutGramSum (F₁ F₂ : PTm 2) (L N x₁ x₂ : PTm n) : PTm n :=
  RationalFiniteSum.sum (readoutGramBody F₁ F₂) N (pairT L (pairT x₁ x₂))

ipra_subst readoutGramSum [RationalFiniteSum.subst_sum, subst_pairT]

private theorem cyclicPairingBody_at (F₁ F₂ : PTm 2) (L x₁ x₂ g : PTm n) :
    Γ ⊢[PRAAx] inst2 (cyclicPairingBody F₁ F₂) g (pairT L (pairT x₁ x₂)) ≐
      rationalProduct (cyclicTensor L) L (inst2 F₁ g x₁) (cyclicConjugate L (inst2 F₂ g x₂)) := by
  let p := pairT L (pairT x₁ x₂)
  have hL : Γ ⊢[PRAAx] fstT p ≐ L := fst_pair _ _
  have hx₁ : Γ ⊢[PRAAx] fstT (sndT p) ≐ x₁ := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx₂ : Γ ⊢[PRAAx] sndT (sndT p) ≐ x₂ := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![g, p] (cyclicPairingBody F₁ F₂) ≐ _
  simp only [cyclicPairingBody, subst_rationalProduct, subst_cyclicTensor,
    subst_cyclicConjugate, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0)
      (inst2 F₁ (var 1) (var 2)) (cyclicConjugate (var 0) (inst2 F₂ (var 1) (var 3))) : PTm 4)
    with [hL, .eqRefl g, hx₁, hx₂]
    using [subst_rationalProduct, subst_cyclicTensor, subst_cyclicConjugate, subst_inst2]

private theorem readoutGramBody_at (F₁ F₂ : PTm 2) (L x₁ x₂ g : PTm n) :
    Γ ⊢[PRAAx] inst2 (readoutGramBody F₁ F₂) g (pairT L (pairT x₁ x₂)) ≐
      multiply (projectorReadout L (inst2 F₁ g x₁)) (projectorReadout L (inst2 F₂ g x₂)) := by
  let p := pairT L (pairT x₁ x₂)
  have hL : Γ ⊢[PRAAx] fstT p ≐ L := fst_pair _ _
  have hx₁ : Γ ⊢[PRAAx] fstT (sndT p) ≐ x₁ := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx₂ : Γ ⊢[PRAAx] sndT (sndT p) ≐ x₂ := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![g, p] (readoutGramBody F₁ F₂) ≐ _
  simp only [readoutGramBody, subst_multiply, subst_projectorReadout,
    subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (multiply (projectorReadout (var 0) (inst2 F₁ (var 1) (var 2)))
      (projectorReadout (var 0) (inst2 F₂ (var 1) (var 3))) : PTm 4)
    with [hL, .eqRefl g, hx₁, hx₂]
    using [subst_multiply, subst_projectorReadout, subst_inst2]

private theorem cyclicPairingSum_mul_projector_prefix (F₁ F₂ : PTm 2) {L N k x₁ x₂ : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h1 : Γ ⊢[PRAAx] unitInvariantAll F₁ L N x₁)
    (h2 : Γ ⊢[PRAAx] unitInvariantAll F₂ L N x₂) :
    Γ ⊢[PRAAx] le k N ⟶
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₁ F₂ L k x₁ x₂) ≐
      rationalScale L (readoutGramSum F₁ F₂ L k x₁ x₂) (rationalProjector L) := by
  ipra_induct k using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_rationalProduct,
    subst_cyclicTensor, subst_rationalProjector, subst_cyclicPairingSum,
    subst_rationalScale, subst_readoutGramSum]
  · refine .impI ?_
    have hc : (le zero N :: Γ) ⊢[PRAAx]
        rationalProduct (cyclicTensor L) L (rationalProjector L)
          (cyclicPairingSum F₁ F₂ L zero x₁ x₂) ≐
        rationalZero L := by
      unfold cyclicPairingSum
      have h0 : (le zero N :: Γ) ⊢[PRAAx]
          rationalProduct (cyclicTensor L) L (rationalProjector L)
            (rationalVectorSum (cyclicPairingBody F₁ F₂) L zero (pairT L (pairT x₁ x₂))) ≐
          rationalProduct (cyclicTensor L) L (rationalProjector L) (rationalZero L) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L, .eqRefl _, rational_vector_sum_zero (cyclicPairingBody F₁ F₂) L _]
          using [subst_rationalProduct, subst_cyclicTensor]
      exact h0.eqTrans (rational_product_zero_right _ _ _)
    have hr : (le zero N :: Γ) ⊢[PRAAx]
        rationalScale L (readoutGramSum F₁ F₂ L zero x₁ x₂) (rationalProjector L) ≐
        rationalZero L := by
      have hs0 : (le zero N :: Γ) ⊢[PRAAx] readoutGramSum F₁ F₂ L zero x₁ x₂ ≐ natCode zero :=
        sum_zero_natCode (readoutGramBody F₁ F₂) _
      have h0 : (le zero N :: Γ) ⊢[PRAAx]
          rationalScale L (readoutGramSum F₁ F₂ L zero x₁ x₂) (rationalProjector L) ≐
          rationalScale L (natCode zero) (rationalProjector L) := by
        ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L, hs0, .eqRefl _] using [subst_rationalScale]
      exact h0.eqTrans (rationalScale_zero_vec L _)
    exact hc.eqTrans hr.eqSymm
  · ipra_step [ih] with [hL, h1, h2]
      using [Fm.subst_imp, subst_le, subst_rationalProduct, subst_cyclicTensor,
        subst_rationalProjector, subst_cyclicPairingSum, subst_rationalScale,
        subst_readoutGramSum, subst_unitInvariantAll]
    ipra_scope j sh Δ0 shifting [L]
    refine .impI ?_
    let N' := sh N; let x₁' := sh x₁; let x₂' := sh x₂
    let Δ := le (succ j) N' :: Δ0
    have hlt_j : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
    have hle_j : Δ ⊢[PRAAx] le j N' := le_trans (le_succ_self j) hlt_j
    have hL' : Δ ⊢[PRAAx] le one L' := Prf.wk (ψ := le (succ j) N') hL
    have h1j := unitInvariantAll_at (Prf.wk (ψ := le (succ j) N') h1) hlt_j
    have h2j := unitInvariantAll_at (Prf.wk (ψ := le (succ j) N') h2) hlt_j
    have hih' : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L')
          (cyclicPairingSum F₁ F₂ L' j x₁' x₂') ≐
        rationalScale L' (readoutGramSum F₁ F₂ L' j x₁' x₂') (rationalProjector L') :=
      (Prf.wk (ψ := le (succ j) N') ih).impE hle_j
    have hstep_vec : Δ ⊢[PRAAx]
        cyclicPairingSum F₁ F₂ L' (succ j) x₁' x₂' ≐
        rationalAdd L' (cyclicPairingSum F₁ F₂ L' j x₁' x₂')
          (rationalProduct (cyclicTensor L') L' (inst2 F₁ j x₁')
            (cyclicConjugate L' (inst2 F₂ j x₂'))) := by
      unfold cyclicPairingSum
      exact (rational_vector_sum_succ (cyclicPairingBody F₁ F₂) L' j _).eqTrans
        (rationalAdd_congr_right (cyclicPairingBody_at F₁ F₂ L' x₁' x₂' j))
    have hL1 : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L')
          (cyclicPairingSum F₁ F₂ L' (succ j) x₁' x₂') ≐
        rationalAdd L'
          (rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (cyclicPairingSum F₁ F₂ L' j x₁' x₂'))
          (rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (rationalProduct (cyclicTensor L') L' (inst2 F₁ j x₁')
              (cyclicConjugate L' (inst2 F₂ j x₂')))) := by
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (cyclicPairingSum F₁ F₂ L' (succ j) x₁' x₂') ≐
          rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (rationalAdd L' (cyclicPairingSum F₁ F₂ L' j x₁' x₂')
              (rationalProduct (cyclicTensor L') L' (inst2 F₁ j x₁')
                (cyclicConjugate L' (inst2 F₂ j x₂')))) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L', .eqRefl _, hstep_vec] using [subst_rationalProduct, subst_cyclicTensor]
      exact hc.eqTrans (rational_product_add_right _ _ _ _ _)
    have hL2 : Δ ⊢[PRAAx]
        rationalAdd L'
          (rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (cyclicPairingSum F₁ F₂ L' j x₁' x₂'))
          (rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (rationalProduct (cyclicTensor L') L' (inst2 F₁ j x₁')
              (cyclicConjugate L' (inst2 F₂ j x₂')))) ≐
        rationalScale L'
          (add (readoutGramSum F₁ F₂ L' j x₁' x₂')
            (multiply (projectorReadout L' (inst2 F₁ j x₁'))
              (projectorReadout L' (inst2 F₂ j x₂'))))
          (rationalProjector L') := by
      have hc : Δ ⊢[PRAAx]
          rationalAdd L'
            (rationalProduct (cyclicTensor L') L' (rationalProjector L')
              (cyclicPairingSum F₁ F₂ L' j x₁' x₂'))
            (rationalProduct (cyclicTensor L') L' (rationalProjector L')
              (rationalProduct (cyclicTensor L') L' (inst2 F₁ j x₁')
                (cyclicConjugate L' (inst2 F₂ j x₂')))) ≐
          rationalAdd L'
            (rationalScale L' (readoutGramSum F₁ F₂ L' j x₁' x₂') (rationalProjector L'))
            (rationalScale L' (multiply (projectorReadout L' (inst2 F₁ j x₁'))
              (projectorReadout L' (inst2 F₂ j x₂'))) (rationalProjector L')) := by
        exact (rationalAdd_congr_left hih').eqTrans
          (rationalAdd_congr_right (projector_unitInvariant_pairing hL' h1j h2j))
      exact hc.eqTrans (rationalAdd_scale_mul L' _ _ _)
    have hstep_sum : Δ ⊢[PRAAx]
        readoutGramSum F₁ F₂ L' (succ j) x₁' x₂' ≐
        add (readoutGramSum F₁ F₂ L' j x₁' x₂')
          (multiply (projectorReadout L' (inst2 F₁ j x₁'))
            (projectorReadout L' (inst2 F₂ j x₂'))) := by
      unfold readoutGramSum
      exact (RationalFiniteSum.sum_succ (readoutGramBody F₁ F₂) j _).eqTrans
        (add_congr (.eqRefl _) (readoutGramBody_at F₁ F₂ L' x₁' x₂' j))
    have hR : Δ ⊢[PRAAx]
        rationalScale L'
          (add (readoutGramSum F₁ F₂ L' j x₁' x₂')
            (multiply (projectorReadout L' (inst2 F₁ j x₁'))
              (projectorReadout L' (inst2 F₂ j x₂'))))
          (rationalProjector L') ≐
        rationalScale L' (readoutGramSum F₁ F₂ L' (succ j) x₁' x₂') (rationalProjector L') := by
      ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl L', hstep_sum.eqSymm, .eqRefl _] using [subst_rationalScale]
    exact hL1.eqTrans (hL2.eqTrans hR)

/-- Exact projected Gram readout of a paired sum of `rationalUnitInvariant` vectors. -/
theorem cyclicPairingSum_mul_projector (F₁ F₂ : PTm 2) {L N x₁ x₂ : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h1 : Γ ⊢[PRAAx] unitInvariantAll F₁ L N x₁)
    (h2 : Γ ⊢[PRAAx] unitInvariantAll F₂ L N x₂) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₁ F₂ L N x₁ x₂) ≐
      rationalScale L (readoutGramSum F₁ F₂ L N x₁ x₂) (rationalProjector L) :=
  (cyclicPairingSum_mul_projector_prefix F₁ F₂ hL h1 h2).impE (le_refl N)

/-- Scalar extraction from a projected pairing sum identity. -/
theorem readoutGramSum_eq_of_proj_eq (F₁ F₂ : PTm 2) {L N x₁ x₂ C : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h1 : Γ ⊢[PRAAx] unitInvariantAll F₁ L N x₁)
    (h2 : Γ ⊢[PRAAx] unitInvariantAll F₂ L N x₂)
    (hproj : Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₁ F₂ L N x₁ x₂) ≐
      rationalScale L C (rationalProjector L)) :
    Γ ⊢[PRAAx] readoutGramSum F₁ F₂ L N x₁ x₂ ≐ RationalArithmetic.recode C :=
  (normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _)).eqSymm.eqTrans
    (projector_scale_cancel hL
      ((cyclicPairingSum_mul_projector F₁ F₂ hL h1 h2).eqSymm.eqTrans hproj))

/-- Orthogonality readout: when the projected cyclic pairing sum vanishes, the scalar
Gram sum is `natCode zero`. -/
theorem readoutGramSum_orthogonality (F₁ F₂ : PTm 2) {L N x₁ x₂ : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h1 : Γ ⊢[PRAAx] unitInvariantAll F₁ L N x₁)
    (h2 : Γ ⊢[PRAAx] unitInvariantAll F₂ L N x₂)
    (hproj : Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₁ F₂ L N x₁ x₂) ≐
      rationalZero L) :
    Γ ⊢[PRAAx] readoutGramSum F₁ F₂ L N x₁ x₂ ≐ natCode zero :=
  (readoutGramSum_eq_of_proj_eq F₁ F₂ hL h1 h2
    (hproj.eqTrans (rationalScale_zero_vec L _).eqSymm)).eqTrans (recode_natCode_id zero)

/-- Natural-scalar readout: when the projected cyclic pairing sum equals `natCode M · E_L`,
the scalar Gram sum equals `natCode M`. -/
theorem readoutGramSum_self_eq_nat (F₁ F₂ : PTm 2) {L N x₁ x₂ M : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h1 : Γ ⊢[PRAAx] unitInvariantAll F₁ L N x₁)
    (h2 : Γ ⊢[PRAAx] unitInvariantAll F₂ L N x₂)
    (hproj : Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₁ F₂ L N x₁ x₂) ≐
      rationalScale L (natCode M) (rationalProjector L)) :
    Γ ⊢[PRAAx] readoutGramSum F₁ F₂ L N x₁ x₂ ≐ natCode M :=
  (readoutGramSum_eq_of_proj_eq F₁ F₂ hL h1 h2 hproj).eqTrans (recode_natCode_id M)

private def readoutDiffBody (F₁ F₂ : PTm 2) : PTm 2 :=
  let L := fstT (var 1)
  let x₁ := fstT (sndT (var 1))
  let x₂ := sndT (sndT (var 1))
  subtract (projectorReadout L (inst2 F₁ (var 0) x₁))
    (projectorReadout L (inst2 F₂ (var 0) x₂))

private theorem readoutDiffBody_at (F₁ F₂ : PTm 2) (L x₁ x₂ g : PTm n) :
    Γ ⊢[PRAAx] inst2 (readoutDiffBody F₁ F₂) g (pairT L (pairT x₁ x₂)) ≐
      subtract (projectorReadout L (inst2 F₁ g x₁)) (projectorReadout L (inst2 F₂ g x₂)) := by
  let p := pairT L (pairT x₁ x₂)
  have hL : Γ ⊢[PRAAx] fstT p ≐ L := fst_pair _ _
  have hx₁ : Γ ⊢[PRAAx] fstT (sndT p) ≐ x₁ := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx₂ : Γ ⊢[PRAAx] sndT (sndT p) ≐ x₂ := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![g, p] (readoutDiffBody F₁ F₂) ≐ _
  simp only [readoutDiffBody, subst_subtract, subst_projectorReadout,
    subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (subtract (projectorReadout (var 0) (inst2 F₁ (var 1) (var 2)))
      (projectorReadout (var 0) (inst2 F₂ (var 1) (var 3))) : PTm 4)
    with [hL, .eqRefl g, hx₁, hx₂]
    using [subst_subtract, subst_projectorReadout, subst_inst2]

/-- Pointwise order-independence via squared-difference vanishing
(`single_place_packets.md` line 193): if `F₁, F₂` are `rationalUnitInvariant L` and
have identical projected self- and cross-pairings `C · E_L`, then their scalar
readouts agree at every index `g < N`. -/
theorem readout_eq_of_same_projected_pairing (F₁ F₂ : PTm 2) {L N g x₁ x₂ C : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (h1 : Γ ⊢[PRAAx] unitInvariantAll F₁ L N x₁)
    (h2 : Γ ⊢[PRAAx] unitInvariantAll F₂ L N x₂)
    (h11 : Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₁ F₁ L N x₁ x₁) ≐ rationalScale L C (rationalProjector L))
    (h22 : Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₂ F₂ L N x₂ x₂) ≐ rationalScale L C (rationalProjector L))
    (h12 : Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum F₁ F₂ L N x₁ x₂) ≐ rationalScale L C (rationalProjector L))
    (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] projectorReadout L (inst2 F₁ g x₁) ≐ projectorReadout L (inst2 F₂ g x₂) := by
  have hg11 := readoutGramSum_eq_of_proj_eq F₁ F₁ hL h1 h1 h11
  have hg22 := readoutGramSum_eq_of_proj_eq F₂ F₂ hL h2 h2 h22
  have hg12 := readoutGramSum_eq_of_proj_eq F₁ F₂ hL h1 h2 h12
  have hexpand : Γ ⊢[PRAAx]
      RationalFiniteSum.sum (squareBody (readoutDiffBody F₁ F₂)) N (pairT L (pairT x₁ x₂)) ≐
      subtract (add (readoutGramSum F₁ F₁ L N x₁ x₁) (readoutGramSum F₂ F₂ L N x₂ x₂))
        (add (readoutGramSum F₁ F₂ L N x₁ x₂) (readoutGramSum F₁ F₂ L N x₁ x₂)) := by
    ipra_induct N using [RationalFiniteSum.subst_sum, subst_subtract, subst_add,
      subst_readoutGramSum, subst_pairT]
    · refine (sum_zero_natCode _ _).eqTrans ?_
      have hz11 : Γ ⊢[PRAAx] readoutGramSum F₁ F₁ L zero x₁ x₁ ≐ natCode zero :=
        sum_zero_natCode (readoutGramBody F₁ F₁) _
      have hz22 : Γ ⊢[PRAAx] readoutGramSum F₂ F₂ L zero x₂ x₂ ≐ natCode zero :=
        sum_zero_natCode (readoutGramBody F₂ F₂) _
      have hz12 : Γ ⊢[PRAAx] readoutGramSum F₁ F₂ L zero x₁ x₂ ≐ natCode zero :=
        sum_zero_natCode (readoutGramBody F₁ F₂) _
      have h0 : Γ ⊢[PRAAx]
          subtract (add (readoutGramSum F₁ F₁ L zero x₁ x₁) (readoutGramSum F₂ F₂ L zero x₂ x₂))
            (add (readoutGramSum F₁ F₂ L zero x₁ x₂) (readoutGramSum F₁ F₂ L zero x₁ x₂)) ≐
          natCode zero :=
        (subtract_congr (add_congr hz11 hz22) (add_congr hz12 hz12)).eqTrans
          (subtract_self (add (natCode zero) (natCode zero)))
      exact h0.eqSymm
    · ipra_step [ih] using [RationalFiniteSum.subst_sum, subst_subtract, subst_add,
        subst_readoutGramSum, subst_pairT]
      ipra_scope k sh Δ shifting [L]
      let x₁' := sh x₁; let x₂' := sh x₂
      let pl' := pairT L' (pairT x₁' x₂')
      let a := projectorReadout L' (inst2 F₁ k x₁')
      let b := projectorReadout L' (inst2 F₂ k x₂')
      let s11 := readoutGramSum F₁ F₁ L' k x₁' x₁'
      let s22 := readoutGramSum F₂ F₂ L' k x₂' x₂'
      let s12 := readoutGramSum F₁ F₂ L' k x₁' x₂'
      have hsq_term : Δ ⊢[PRAAx]
          multiply (subtract a b) (subtract a b) ≐
          subtract (add (multiply a a) (multiply b b)) (add (multiply a b) (multiply a b)) := by
        have hda := denominator_positive (Γ := Δ) a
        have hdb := denominator_positive (Γ := Δ) b
        have hsub_rep := RationalRepresentations.represents_add (Γ := Δ) a (negative b) _ _ _ _
          (RationalRepresentations.represents_self a) (RationalArithmetic.negative_value b)
        have hl := RationalRepresentations.represents_multiply (Γ := Δ) (subtract a b) (subtract a b)
          _ _ _ _ hsub_rep hsub_rep
        have hpos_rep := RationalRepresentations.represents_add (Γ := Δ) (multiply a a) (multiply b b)
          _ _ _ _ (multiply_value a a) (multiply_value b b)
        have hneg_add_rep := RationalRepresentations.represents_add (Γ := Δ) (multiply a b) (multiply a b)
          _ _ _ _ (multiply_value a b) (multiply_value a b)
        have hneg_rep := RationalRepresentations.represents_negative (Γ := Δ)
          (add (multiply a b) (multiply a b)) _ _ hneg_add_rep
        have hr := RationalRepresentations.represents_add (Γ := Δ)
          (add (multiply a a) (multiply b b)) (negative (add (multiply a b) (multiply a b)))
          _ _ _ _ hpos_rep hneg_rep
        have hdl := positive_product (positive_product hda hdb) (positive_product hda hdb)
        have hdr := positive_product
          (positive_product (positive_product hda hda) (positive_product hdb hdb))
          (positive_product (positive_product hda hdb) (positive_product hda hdb))
        refine RationalFiniteSum.canonical_equal _ _ _ _ _ _
          (multiply_guard _ _) (add_guard _ _) hl hr hdl hdr ?_
        apply ZT.derive
        simp only [RationalArithmetic.productDenominator, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg,
          ZT.toZ_ofNat, Q.mk_mul, map_mul]
        ring
      have hterm_eq : Δ ⊢[PRAAx]
          term (squareBody (readoutDiffBody F₁ F₂)) k pl' ≐
          subtract (add (multiply a a) (multiply b b)) (add (multiply a b) (multiply a b)) := by
        have h1 : Δ ⊢[PRAAx] term (squareBody (readoutDiffBody F₁ F₂)) k pl' ≐
            multiply (subtract a b) (subtract a b) := by
          unfold term
          rw [inst2_squareBody]
          exact multiply_congr (readoutDiffBody_at F₁ F₂ L' x₁' x₂' k)
            (readoutDiffBody_at F₁ F₂ L' x₁' x₂' k)
        exact h1.eqTrans hsq_term
      have hs11' : Δ ⊢[PRAAx] readoutGramSum F₁ F₁ L' (succ k) x₁' x₁' ≐ add s11 (multiply a a) :=
        (RationalFiniteSum.sum_succ (readoutGramBody F₁ F₁) k _).eqTrans
          (add_congr (.eqRefl _) (readoutGramBody_at F₁ F₁ L' x₁' x₁' k))
      have hs22' : Δ ⊢[PRAAx] readoutGramSum F₂ F₂ L' (succ k) x₂' x₂' ≐ add s22 (multiply b b) :=
        (RationalFiniteSum.sum_succ (readoutGramBody F₂ F₂) k _).eqTrans
          (add_congr (.eqRefl _) (readoutGramBody_at F₂ F₂ L' x₂' x₂' k))
      have hs12' : Δ ⊢[PRAAx] readoutGramSum F₁ F₂ L' (succ k) x₁' x₂' ≐ add s12 (multiply a b) :=
        (RationalFiniteSum.sum_succ (readoutGramBody F₁ F₂) k _).eqTrans
          (add_congr (.eqRefl _) (readoutGramBody_at F₁ F₂ L' x₁' x₂' k))
      have hrearr : Δ ⊢[PRAAx]
          add (subtract (add s11 s22) (add s12 s12))
            (subtract (add (multiply a a) (multiply b b)) (add (multiply a b) (multiply a b))) ≐
          subtract (add (add s11 (multiply a a)) (add s22 (multiply b b)))
            (add (add s12 (multiply a b)) (add s12 (multiply a b))) := by
        unfold subtract
        exact (RationalAlgebra.add_shuffle _ _ _ _).eqTrans
          (add_congr
            (RationalAlgebra.add_shuffle s11 s22 (multiply a a) (multiply b b))
            ((RationalAlgebra.negative_add _ _).eqSymm.eqTrans
              (RationalAlgebra.negative_congr
                (RationalAlgebra.add_shuffle s12 s12 (multiply a b) (multiply a b)))))
      have hsrhs : Δ ⊢[PRAAx]
          subtract (add (add s11 (multiply a a)) (add s22 (multiply b b)))
            (add (add s12 (multiply a b)) (add s12 (multiply a b))) ≐
          subtract (add (readoutGramSum F₁ F₁ L' (succ k) x₁' x₁')
              (readoutGramSum F₂ F₂ L' (succ k) x₂' x₂'))
            (add (readoutGramSum F₁ F₂ L' (succ k) x₁' x₂')
              (readoutGramSum F₁ F₂ L' (succ k) x₁' x₂')) :=
        subtract_congr (add_congr hs11'.eqSymm hs22'.eqSymm) (add_congr hs12'.eqSymm hs12'.eqSymm)
      exact (RationalFiniteSum.sum_succ _ k pl').eqTrans
        ((add_congr ih hterm_eq).eqTrans (hrearr.eqTrans hsrhs))
  have hsum0 : Γ ⊢[PRAAx]
      RationalFiniteSum.sum (squareBody (readoutDiffBody F₁ F₂)) N (pairT L (pairT x₁ x₂)) ≐
      natCode zero :=
    hexpand.eqTrans
      ((subtract_congr (add_congr hg11 hg22) (add_congr hg12 hg12)).eqTrans
        (subtract_self (add (RationalArithmetic.recode C) (RationalArithmetic.recode C))))
  have hdiff0 : Γ ⊢[PRAAx]
      RationalArithmetic.recode
        (subtract (projectorReadout L (inst2 F₁ g x₁)) (projectorReadout L (inst2 F₂ g x₂))) ≐
      natCode zero :=
    (recode_congr_local (readoutDiffBody_at F₁ F₂ L x₁ x₂ g)).eqSymm.eqTrans
      (rational_sum_squares_zero_at (readoutDiffBody F₁ F₂) hsum0 hg)
  have hreq : Γ ⊢[PRAAx]
      rationalEq (projectorReadout L (inst2 F₁ g x₁)) (projectorReadout L (inst2 F₂ g x₂)) := by
    let a := projectorReadout L (inst2 F₁ g x₁)
    let b := projectorReadout L (inst2 F₂ g x₂)
    have hsub0 : Γ ⊢[PRAAx] rationalEq (subtract a b) RationalGaussianEmbedding.scalarZero :=
      rationalEq_trans (rationalEq_symm (RationalArithmetic.recode_equal (subtract a b)))
        (rationalEq_of_eq hdiff0)
    have hadd_eq : Γ ⊢[PRAAx]
        rationalEq (add (subtract a b) b) (add RationalGaussianEmbedding.scalarZero b) :=
      RationalDivision.rationalEq_add_congr hsub0 (rationalEq_refl b)
    have hrec_eq : Γ ⊢[PRAAx] rationalEq (RationalArithmetic.recode a) (RationalArithmetic.recode b) :=
      rationalEq_trans
        (rationalEq_of_eq (RationalDivision.add_subtract_cancel a b).eqSymm)
        (rationalEq_trans hadd_eq (rationalEq_of_eq (RationalDivision.add_zero_left b)))
    have ha_eq := RationalArithmetic.recode_equal (Γ := Γ) a
    exact rationalEq_trans (rationalEq_symm ha_eq)
      (rationalEq_trans hrec_eq (RationalArithmetic.recode_equal b))
  have hz_eq : Γ ⊢[PRAAx]
      ZT.eq (numeratorOf (projectorReadout L (inst2 F₁ g x₁)) *
          ZT.ofNat (denominatorOf (projectorReadout L (inst2 F₂ g x₂))))
        (numeratorOf (projectorReadout L (inst2 F₂ g x₂)) *
          ZT.ofNat (denominatorOf (projectorReadout L (inst2 F₁ g x₁)))) := by
    apply ZT.derive
    have he := natEq hreq
    simp only [RationalArgmin.left, Q.mk_add, Q.mk_mul, map_add, map_mul] at he
    rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    linear_combination he
  exact well_formed_unique _ _ (multiply_guard _ _) (multiply_guard _ _) hz_eq

/-! ## Section C — Unit-dilation equivariance, permutation invariance, and grouped-packet budget -/

/-- Unit-dilation equivariance of `frobOrbitVec`:
`dilate M u (frobOrbitVec M p m (u * b) e) ≐ frobOrbitVec M p m b e`. -/
theorem dilate_frobOrbitVec {M p m u b e : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] dilate M u (frobOrbitVec M p m (u * b) e) ≐ frobOrbitVec M p m b e := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM] using [subst_dilate, subst_frobOrbitVec, PTm.subst_mul]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: Γ.map Fm.shift
  have hM' : Δ ⊢[PRAAx] le one (S M) := hM
  have hu' : Δ ⊢[PRAAx] gcd (S u) (S M) ≐ one := (shift_gcd_one hu).wk
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (S u * c) (S M)) (S M) :=
    (div_mod_at (pos_of_one_le hM')).andE₂
  have h1 := dilate_at (S u) (frobOrbitVec (S M) (S p) (S m) (S u * S b) (S e)) hc
  have h2 := frobOrbitVec_at (S M) (S p) (S m) (S u * S b) (S e) (rem (S u * c) (S M)) hrem_lt
  have h3 := frobHitCount_unit_mul (p := S p) (m := S m) (b := S b) (e := S e) hM' hu' hc
  have h4 := frobOrbitVec_at (S M) (S p) (S m) (S b) (S e) c hc
  exact h1.eqTrans (h2.eqTrans ((natCode_congr h3).eqTrans h4.eqSymm))

/-- Unit-dilation equivariance of period-refined Frobenius orbit embeddings. -/
theorem dilate_embed_frobOrbitVec {M K p m u b e : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] gcd u (M * K) ≐ one) :
    Γ ⊢[PRAAx] dilate (M * K) u (embedVector M K (frobOrbitVec M p m (u * b) e)) ≐
      embedVector M K (frobOrbitVec M p m b e) := by
  have huM : Γ ⊢[PRAAx] gcd u M ≐ one :=
    Gcd.coprime_divisors hu (LeanProofs.IPRA.dvd_refl u)
      (DiophantineNumberTheory.Coprime.dvd_of_eq' (pos_of_one_le hM) (w := K) (.eqRefl (M * K)))
  have h1 := (embedVector_dilate M K u (frobOrbitVec M p m (u * b) e) hM hK hu).eqSymm
  have h2 : Γ ⊢[PRAAx]
      embedVector M K (dilate M u (frobOrbitVec M p m (u * b) e)) ≐
      embedVector M K (frobOrbitVec M p m b e) := by
    ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl M, .eqRefl K, dilate_frobOrbitVec hM huM] using [subst_embedVector]
  exact h1.eqTrans h2

private theorem dilate_basis_zero {L u : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hu : Γ ⊢[PRAAx] gcd u L ≐ one) :
    Γ ⊢[PRAAx] dilate L u (rationalBasis L zero) ≐ rationalBasis L zero := by
  refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hL] using [subst_dilate, subst_rationalBasis]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S L) :: Γ.map Fm.shift
  have hL' : Δ ⊢[PRAAx] le one (S L) := hL
  have hu' : Δ ⊢[PRAAx] gcd (S u) (S L) ≐ one := (shift_gcd_one hu).wk
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (S u * c) (S L)) (S L) :=
    (div_mod_at (pos_of_one_le hL')).andE₂
  have h1 := dilate_at (S u) (rationalBasis (S L) zero) hc
  have h2 := rational_basis_at (S L) zero (rem (S u * c) (S L)) hrem_lt
  have h3 := rational_basis_at (S L) zero c hc
  have heqb : Δ ⊢[PRAAx] eqb (rem (S u * c) (S L)) zero ≐ eqb c zero := by
    refine .orE (eq_or_ne c zero) ?_ ?_
    · have hz : (c ≐ zero) :: Δ ⊢[PRAAx] rem (S u * c) (S L) ≐ zero :=
        (congrAp2 remF ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans
          (rem_zero (S L))
      exact (eqb_of_eq hz).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
    · have hne : (neg (c ≐ zero)) :: Δ ⊢[PRAAx] neg (rem (S u * c) (S L) ≐ zero) := by
        refine .impI ?_
        have hdm : (rem (S u * c) (S L) ≐ zero) :: (neg (c ≐ zero)) :: Δ ⊢[PRAAx] S u * c ≐ S L * quo (S u * c) (S L) + rem (S u * c) (S L) := (div_mod_at (pos_of_one_le hL'.wk.wk)).andE₁
        have hmul_eq : _ ⊢[PRAAx] S u * c ≐ S L * quo (S u * c) (S L) :=
          hdm.eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))
        have hd : _ ⊢[PRAAx] dvd (S L) (S u * c) :=
          DiophantineNumberTheory.Coprime.dvd_of_eq' (pos_of_one_le hL'.wk.wk) hmul_eq
        have hcop : (rem (S u * c) (S L) ≐ zero) :: (neg (c ≐ zero)) :: Δ ⊢[PRAAx] gcd (S L) (S u) ≐ one :=
          (Gcd.gcd_comm (Γ := (rem (S u * c) (S L) ≐ zero) :: (neg (c ≐ zero)) :: Δ) (S L) (S u)).eqTrans hu'.wk.wk
        have hdc : _ ⊢[PRAAx] dvd (S L) c :=
          DiophantineNumberTheory.Coprime.gauss (pos_of_one_le hL'.wk.wk) hcop hd
        have hc_ne : (rem (S u * c) (S L) ≐ zero) :: (neg (c ≐ zero)) :: Δ ⊢[PRAAx] neg (c ≐ zero) :=
          Prf.hyp (List.Mem.tail _ (List.Mem.head _))
        have hcpos : (rem (S u * c) (S L) ≐ zero) :: (neg (c ≐ zero)) :: Δ ⊢[PRAAx] c ≐ succ (pred c) :=
          pos_of_one_le (one_le_of_ne_zero hc_ne)
        have hle := dvd_le_of_pos hdc hcpos
        exact lt_irrefl c .bot (le_trans hc.wk.wk hle)
      exact (eqb_of_ne hne).eqTrans (eqb_of_ne Prf.hyp0).eqSymm
  exact h1.eqTrans (h2.eqTrans ((natCode_congr heqb).eqTrans h3.eqSymm))

/-- Embedded single-factor Frobenius orbit vector extracted from row `i` of `F`. -/
def frobOrbitEmbedding (F : PTm 2) (p i x : PTm n) : PTm n :=
  let r := inst2 F i x
  let M := fstT (fstT r)
  let K := sndT (fstT r)
  let m := fstT (sndT r)
  let b := fstT (sndT (sndT r))
  let e := sndT (sndT (sndT r))
  embedVector M K (frobOrbitVec M p m b e)

ipra_subst frobOrbitEmbedding [subst_embedVector, subst_frobOrbitVec,
  subst_inst2, subst_fstT, subst_sndT]

/-- Scales the orbit representative `b` in row `i` of `F` by `u` (parameter `pairT u x`). -/
def frobOrbitScaleBody (F : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let r := inst2 F (var 0) (sndT (var 1))
  let M := fstT (fstT r)
  let K := sndT (fstT r)
  let m := fstT (sndT r)
  let b := fstT (sndT (sndT r))
  let e := sndT (sndT (sndT r))
  pairT (pairT M K) (pairT m (pairT (u * b) e))

/-- Validity of a length-`s` tuple of orbit-factor periods `(M_i, K_i)` with `M_i * K_i = L`. -/
def frobOrbitTupleValid (F : PTm 2) (L s x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let r := inst2 F (var 0) (Syn.shift x)
    le one (fstT (fstT r)) ⋏ le one (sndT (fstT r)) ⋏
      (fstT (fstT r) * sndT (fstT r) ≐ Syn.shift L))

private theorem subst_frobOrbitTupleValid {k r : ℕ} (σ : Fin k → PTm r)
    (F : PTm 2) (L s x : PTm k) :
    (frobOrbitTupleValid F L s x).subst σ =
      frobOrbitTupleValid F (Syn.subst σ L) (Syn.subst σ s) (Syn.subst σ x) := by
  simp only [frobOrbitTupleValid, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_eq,
    subst_lt, subst_le, subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul,
    subst_one_local, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem frobOrbitTupleValid_at {F : PTm 2} {L s i x : PTm n}
    (h : Γ ⊢[PRAAx] frobOrbitTupleValid F L s x) (hi : Γ ⊢[PRAAx] lt i s) :
    let r := inst2 F i x
    Γ ⊢[PRAAx] le one (fstT (fstT r)) ⋏ le one (sndT (fstT r)) ⋏
      (fstT (fstT r) * sndT (fstT r) ≐ L) := by
  unfold frobOrbitTupleValid at h
  have h1 := h.allE i
  have h2 : Γ ⊢[PRAAx] lt i s ⟶
      let r := inst2 F i x
      le one (fstT (fstT r)) ⋏ le one (sndT (fstT r)) ⋏
        (fstT (fstT r) * sndT (fstT r) ≐ L) := by
    simpa only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le,
      subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul, subst_one_local,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_succ_id] using h1
  exact h2.impE hi

private def multiFrobOrbitBase : PTm 1 := rationalBasis (fstT (var 0)) zero

private def multiFrobOrbitStep (F : PTm 2) : PTm 3 :=
  let L := fstT (var 2)
  let p := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  rationalProduct (cyclicTensor L) L (var 1) (frobOrbitEmbedding F p (var 0) x)

/-- Iterated cyclic product of the first `s` embedded Frobenius orbit vectors at period `L`. -/
def multiFrobOrbitProd (F : PTm 2) (L p s x : PTm n) : PTm n :=
  ap2 (rec2 multiFrobOrbitBase (multiFrobOrbitStep F)) s (pairT L (pairT p x))

ipra_subst multiFrobOrbitProd [subst_ap2, subst_pairT]

/-- Base case `s = 0`: `multiFrobOrbitProd F L p zero x ≐ rationalBasis L zero`. -/
theorem multiFrobOrbitProd_zero (F : PTm 2) (L p x : PTm n) :
    Γ ⊢[PRAAx] multiFrobOrbitProd F L p zero x ≐ rationalBasis L zero := by
  unfold multiFrobOrbitProd
  refine (rec2_zero multiFrobOrbitBase (multiFrobOrbitStep F) (pairT L (pairT p x))).eqTrans ?_
  ipra_eval [multiFrobOrbitBase, subst_rationalBasis]

/-- Step case `s + 1`: multiplies by `frobOrbitEmbedding F p s x`. -/
theorem multiFrobOrbitProd_succ (F : PTm 2) (L p s x : PTm n) :
    Γ ⊢[PRAAx] multiFrobOrbitProd F L p (succ s) x ≐
      rationalProduct (cyclicTensor L) L (multiFrobOrbitProd F L p s x)
        (frobOrbitEmbedding F p s x) := by
  unfold multiFrobOrbitProd
  refine (rec2_succ multiFrobOrbitBase (multiFrobOrbitStep F) s (pairT L (pairT p x))).eqTrans ?_
  simp only [multiFrobOrbitStep, subst_rationalProduct, subst_cyclicTensor,
    subst_frobOrbitEmbedding, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hL : Γ ⊢[PRAAx] fstT (pairT L (pairT p x)) ≐ L := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (sndT (pairT L (pairT p x))) ≐ p :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx : Γ ⊢[PRAAx] sndT (sndT (pairT L (pairT p x))) ≐ x :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1)
      (frobOrbitEmbedding F (var 2) (var 3) (var 4)) : PTm 5)
    with [hL, .eqRefl _, hp, .eqRefl s, hx]
    using [subst_rationalProduct, subst_cyclicTensor, subst_frobOrbitEmbedding]

private theorem dilate_multiFrobOrbitProd_prefix (F : PTm 2) {L p s k u x : PTm n}
    (hL : Γ ⊢[PRAAx] le two L) (hu : Γ ⊢[PRAAx] gcd u L ≐ one)
    (hval : Γ ⊢[PRAAx] frobOrbitTupleValid F L s x) :
    Γ ⊢[PRAAx] le k s ⟶
      dilate L u (multiFrobOrbitProd (frobOrbitScaleBody F) L p k (pairT u x)) ≐
        multiFrobOrbitProd F L p k x := by
  ipra_induct k using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_dilate,
    subst_multiFrobOrbitProd, subst_pairT]
  · refine .impI ?_
    have h1 : (le zero s :: Γ) ⊢[PRAAx]
        dilate L u (multiFrobOrbitProd (frobOrbitScaleBody F) L p zero (pairT u x)) ≐
        dilate L u (rationalBasis L zero) := by
      ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl L, .eqRefl u, multiFrobOrbitProd_zero (frobOrbitScaleBody F) L p (pairT u x)]
        using [subst_dilate]
    exact h1.eqTrans ((dilate_basis_zero (le_trans Common.one_le_two hL.wk) hu.wk).eqTrans
      (multiFrobOrbitProd_zero F L p x).eqSymm)
  · ipra_step [ih] with [hL, hval]
      using [Fm.subst_imp, subst_le, subst_dilate, subst_multiFrobOrbitProd,
        subst_pairT, subst_frobOrbitTupleValid]
    ipra_scope j sh Δ0 shifting [L]
    refine .impI ?_
    let p' := sh p; let s' := sh s; let u' := sh u; let x' := sh x
    let Δ := le (succ j) s' :: Δ0
    have hlt_j : Δ ⊢[PRAAx] lt j s' := Prf.hyp0
    have hle_j : Δ ⊢[PRAAx] le j s' := le_trans (le_succ_self j) hlt_j
    have hL' : Δ ⊢[PRAAx] le two L' := Prf.wk (ψ := le (succ j) s') hL
    have hu' : Δ ⊢[PRAAx] gcd u' L' ≐ one :=
      Prf.wk (ψ := le (succ j) s') (Prf.wk (ψ := _) (shift_gcd_one hu))
    have hval' : Δ ⊢[PRAAx] frobOrbitTupleValid F L' s' x' :=
      Prf.wk (ψ := le (succ j) s') hval
    have hih' : Δ ⊢[PRAAx]
        dilate L' u' (multiFrobOrbitProd (frobOrbitScaleBody F) L' p' j (pairT u' x')) ≐
        multiFrobOrbitProd F L' p' j x' :=
      (Prf.wk (ψ := le (succ j) s') ih).impE hle_j
    have hfac := frobOrbitTupleValid_at hval' hlt_j
    let r := inst2 F j x'
    let Mi := fstT (fstT r); let Ki := sndT (fstT r); let mi := fstT (sndT r)
    let bi := fstT (sndT (sndT r)); let ei := sndT (sndT (sndT r))
    have hMi : Δ ⊢[PRAAx] le one Mi := hfac.andE₁
    have hKi : Δ ⊢[PRAAx] le one Ki := hfac.andE₂.andE₁
    have hMK : Δ ⊢[PRAAx] Mi * Ki ≐ L' := hfac.andE₂.andE₂
    have huMK : Δ ⊢[PRAAx] gcd u' (Mi * Ki) ≐ one :=
      (Gcd.congrGcd (.eqRefl u') hMK).eqTrans hu'
    have hscale_emb : Δ ⊢[PRAAx]
        frobOrbitEmbedding (frobOrbitScaleBody F) p' j (pairT u' x') ≐
        embedVector Mi Ki (frobOrbitVec Mi p' mi (u' * bi) ei) := by
      let r0 := inst2 F j (sndT (pairT u' x'))
      let packed := pairT (pairT (fstT (fstT r0)) (sndT (fstT r0)))
          (pairT (fstT (sndT r0))
            (pairT (fstT (pairT u' x') * fstT (sndT (sndT r0)))
              (sndT (sndT (sndT r0)))))
      have hinst : inst2 (frobOrbitScaleBody F) j (pairT u' x') = packed := by
        change Syn.subst ![j, pairT u' x'] (frobOrbitScaleBody F) = packed
        simp only [frobOrbitScaleBody, subst_pairT, subst_fstT, subst_sndT, PTm.subst_mul,
          subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, packed, r0]
      unfold frobOrbitEmbedding
      dsimp only
      rw [hinst]
      have hfu := fst_pair (Γ := Δ) u' x'
      have hsu := snd_pair (Γ := Δ) u' x'
      have hr : Δ ⊢[PRAAx] r0 ≐ r := congrInst2 F (.eqRefl j) hsu
      have hM_e : Δ ⊢[PRAAx] fstT (fstT packed) ≐ Mi :=
        (congrFst (fst_pair _ _)).eqTrans ((fst_pair _ _).eqTrans (congrFst (congrFst hr)))
      have hK_e : Δ ⊢[PRAAx] sndT (fstT packed) ≐ Ki :=
        (congrSnd (fst_pair _ _)).eqTrans ((snd_pair _ _).eqTrans (congrSnd (congrFst hr)))
      have hm_e : Δ ⊢[PRAAx] fstT (sndT packed) ≐ mi :=
        (congrFst (snd_pair _ _)).eqTrans ((fst_pair _ _).eqTrans (congrFst (congrSnd hr)))
      have hb_e : Δ ⊢[PRAAx] fstT (sndT (sndT packed)) ≐ u' * bi :=
        (congrFst (congrSnd (snd_pair _ _))).eqTrans
          ((congrFst (snd_pair _ _)).eqTrans
            ((fst_pair _ _).eqTrans (congrMul hfu (congrFst (congrSnd (congrSnd hr))))))
      have he_e : Δ ⊢[PRAAx] sndT (sndT (sndT packed)) ≐ ei :=
        (congrSnd (congrSnd (snd_pair _ _))).eqTrans
          ((congrSnd (snd_pair _ _)).eqTrans
            ((snd_pair _ _).eqTrans (congrSnd (congrSnd (congrSnd hr)))))
      ipra_congr (embedVector (var 0) (var 1) (frobOrbitVec (var 0) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
        with [hM_e, hK_e, .eqRefl p', hm_e, hb_e, he_e]
        using [subst_embedVector, subst_frobOrbitVec]
    have hstep_fac : Δ ⊢[PRAAx]
        dilate L' u' (frobOrbitEmbedding (frobOrbitScaleBody F) p' j (pairT u' x')) ≐
        frobOrbitEmbedding F p' j x' := by
      have hc1 : Δ ⊢[PRAAx]
          dilate L' u' (frobOrbitEmbedding (frobOrbitScaleBody F) p' j (pairT u' x')) ≐
          dilate (Mi * Ki) u' (embedVector Mi Ki (frobOrbitVec Mi p' mi (u' * bi) ei)) := by
        ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
          with [hMK.eqSymm, .eqRefl u', hscale_emb] using [subst_dilate]
      exact hc1.eqTrans (dilate_embed_frobOrbitVec hMi hKi huMK)
    have hL1 : Δ ⊢[PRAAx]
        dilate L' u' (multiFrobOrbitProd (frobOrbitScaleBody F) L' p' (succ j) (pairT u' x')) ≐
        rationalProduct (cyclicTensor L') L'
          (dilate L' u' (multiFrobOrbitProd (frobOrbitScaleBody F) L' p' j (pairT u' x')))
          (dilate L' u' (frobOrbitEmbedding (frobOrbitScaleBody F) p' j (pairT u' x'))) := by
      have hc : Δ ⊢[PRAAx]
          dilate L' u' (multiFrobOrbitProd (frobOrbitScaleBody F) L' p' (succ j) (pairT u' x')) ≐
          dilate L' u' (rationalProduct (cyclicTensor L') L'
            (multiFrobOrbitProd (frobOrbitScaleBody F) L' p' j (pairT u' x'))
            (frobOrbitEmbedding (frobOrbitScaleBody F) p' j (pairT u' x'))) := by
        ipra_congr (dilate (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L', .eqRefl u', multiFrobOrbitProd_succ (frobOrbitScaleBody F) L' p' j (pairT u' x')]
          using [subst_dilate]
      exact hc.eqTrans (dilate_product _ _ hL' hu')
    have hL2 : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L'
          (dilate L' u' (multiFrobOrbitProd (frobOrbitScaleBody F) L' p' j (pairT u' x')))
          (dilate L' u' (frobOrbitEmbedding (frobOrbitScaleBody F) p' j (pairT u' x'))) ≐
        rationalProduct (cyclicTensor L') L'
          (multiFrobOrbitProd F L' p' j x') (frobOrbitEmbedding F p' j x') := by
      ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl L', hih', hstep_fac] using [subst_rationalProduct, subst_cyclicTensor]
    exact hL1.eqTrans (hL2.eqTrans (multiFrobOrbitProd_succ F L' p' j x').eqSymm)

/-- Unit-dilation equivariance of multi-factor embedded Frobenius orbit products:
scaling every orbit representative `b_i ↦ u · b_i` applies `dilate L u` to the product. -/
theorem dilate_multiFrobOrbitProd (F : PTm 2) {L p s u x : PTm n}
    (hL : Γ ⊢[PRAAx] le two L) (hu : Γ ⊢[PRAAx] gcd u L ≐ one)
    (hval : Γ ⊢[PRAAx] frobOrbitTupleValid F L s x) :
    Γ ⊢[PRAAx] dilate L u (multiFrobOrbitProd (frobOrbitScaleBody F) L p s (pairT u x)) ≐
      multiFrobOrbitProd F L p s x :=
  (dilate_multiFrobOrbitProd_prefix F hL hu hval).impE (le_refl s)

/-- Unit action on a bounded family `F(t, x)` induced by a permutation `π(t, pairT w x)`. -/
def unitPermAct (F π : PTm 2) (L T x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    gcd (var 0) (Syn.shift L) ≐ one ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift T)) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift L))) ⟶
        entry (inst2 F (Syn.shift (var 0)) (Syn.shift (Syn.shift (Syn.shift x))))
          (rem (Syn.shift (Syn.shift (var 0)) * var 0) (Syn.shift (Syn.shift (Syn.shift L)))) ≐
        entry (inst2 F (inst2 π (Syn.shift (var 0))
            (pairT (Syn.shift (Syn.shift (var 0))) (Syn.shift (Syn.shift (Syn.shift x)))))
            (Syn.shift (Syn.shift (Syn.shift x))))
          (var 0))))

private theorem subst_unitPermAct {k r : ℕ} (σ : Fin k → PTm r)
    (F π : PTm 2) (L T x : PTm k) :
    (unitPermAct F π L T x).subst σ =
      unitPermAct F π (Syn.subst σ L) (Syn.subst σ T) (Syn.subst σ x) := by
  simp only [unitPermAct, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
    subst_entry, subst_inst2, subst_rem_local, PTm.subst_mul, subst_pairT, subst_one_local,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem unitPermAct_at {F π : PTm 2} {L T x w t a : PTm n}
    (h : Γ ⊢[PRAAx] unitPermAct F π L T x)
    (hw : Γ ⊢[PRAAx] lt w L) (hcop : Γ ⊢[PRAAx] gcd w L ≐ one)
    (ht : Γ ⊢[PRAAx] lt t T) (ha : Γ ⊢[PRAAx] lt a L) :
    Γ ⊢[PRAAx] entry (inst2 F t x) (rem (w * a) L) ≐
      entry (inst2 F (inst2 π t (pairT w x)) x) a := by
  have h1 : Γ ⊢[PRAAx] lt w L ⟶ gcd w L ≐ one ⟶
      Fm.all (lt (var 0) (Syn.shift T) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift L)) ⟶
          entry (inst2 F (Syn.shift (var 0)) (Syn.shift (Syn.shift x)))
            (rem (Syn.shift (Syn.shift w) * var 0) (Syn.shift (Syn.shift L))) ≐
          entry (inst2 F (inst2 π (Syn.shift (var 0))
              (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))))
              (Syn.shift (Syn.shift x)))
            (var 0))) := by
    unfold unitPermAct at h
    simpa only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
      subst_entry, subst_inst2, subst_rem_local, PTm.subst_mul, subst_pairT, subst_one_local,
      Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.subst_shift, Syn.shift_subst, subst_inst_succ_id, subst_shift_inst_succ_id, subst_shift2_inst_succ_id] using h.allE w
  have h2 : Γ ⊢[PRAAx] lt t T ⟶
      Fm.all (lt (var 0) (Syn.shift L) ⟶
        entry (inst2 F (Syn.shift t) (Syn.shift x))
          (rem (Syn.shift w * var 0) (Syn.shift L)) ≐
        entry (inst2 F (inst2 π (Syn.shift t)
            (pairT (Syn.shift w) (Syn.shift x)))
            (Syn.shift x))
          (var 0)) := by
    simpa only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
      subst_entry, subst_inst2, subst_rem_local, PTm.subst_mul, subst_pairT, subst_one_local,
      Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.subst_shift, Syn.shift_subst, subst_inst_succ_id, subst_shift_inst_succ_id, subst_shift2_inst_succ_id] using ((h1.impE hw).impE hcop).allE t
  have h3 : Γ ⊢[PRAAx] lt a L ⟶
      entry (inst2 F t x) (rem (w * a) L) ≐
      entry (inst2 F (inst2 π t (pairT w x)) x) a := by
    simpa only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
      subst_entry, subst_inst2, subst_rem_local, PTm.subst_mul, subst_pairT, subst_one_local,
      Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.subst_shift, Syn.shift_subst, subst_inst_succ_id, subst_shift_inst_succ_id, subst_shift2_inst_succ_id] using (h2.impE ht).allE a
  exact h3.impE ha

private def entryAtBody (F : PTm 2) : PTm 2 :=
  entry (inst2 F (var 0) (sndT (var 1))) (fstT (var 1))

private theorem entryAtBody_at (F : PTm 2) (c x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (entryAtBody F) t (pairT c x) ≐ entry (inst2 F t x) c := by
  change Γ ⊢[PRAAx] Syn.subst ![t, pairT c x] (entryAtBody F) ≐ _
  simp only [entryAtBody, subst_entry, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (congrInst2 F (.eqRefl t) (snd_pair c x)) (fst_pair c x)

/-- If every unit `w` modulo `L` permutes the index set `{0, …, T-1}` via `(π, σ)` and
pulls back the `w`-dilated coordinates of `F(t, x)` to `F(π(t, (w, x)), x)`, then
the bounded vector sum `rationalVectorSum F L T x` is `rationalUnitInvariant L`
(`single_place_packets.md` line 197). -/
theorem rationalVectorSum_unitInvariant_of_perm (F π σ : PTm 2) {L T x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hperm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      gcd (var 0) (Syn.shift L) ≐ one ⟶
      RationalPermutationSum.permutes π σ (Syn.shift T) (pairT (var 0) (Syn.shift x))))
    (hact : Γ ⊢[PRAAx] unitPermAct F π L T x) :
    Γ ⊢[PRAAx] rationalUnitInvariant L (rationalVectorSum F L T x) := by
  unfold rationalUnitInvariant
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let w : PTm (n + 2) := var 0
  let a : PTm (n + 2) := S2 (var 0)
  let L2 := S2 (S1 L); let T2 := S2 (S1 T); let x2 := S2 (S1 x)
  let Δ := (gcd w L2 ≐ one) :: lt w L2 :: (lt (var 0) (S1 L)).shift :: (Γ.map Fm.shift).map Fm.shift
  have hcop : Δ ⊢[PRAAx] gcd w L2 ≐ one := Prf.hyp0
  have hw : Δ ⊢[PRAAx] lt w L2 := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
  have ha : Δ ⊢[PRAAx] lt a L2 := by
    simpa only [Δ, a, L2, S2, S1, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) : Δ ⊢[PRAAx] _)
  have hL2 : Δ ⊢[PRAAx] le one L2 := by
    simpa only [Δ, L2, S2, S1, Fm.shift, subst_le, subst_one_local, Syn.shift] using
      hL.shift.shift.wk.wk.wk
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (w * a) L2) L2 := (div_mod_at (pos_of_one_le hL2)).andE₂
  have hperm2 : Δ ⊢[PRAAx] RationalPermutationSum.permutes π σ T2 (pairT w x2) := by
    have hp : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L2) ⟶
        gcd (var 0) (Syn.shift L2) ≐ one ⟶
        RationalPermutationSum.permutes π σ (Syn.shift T2) (pairT (var 0) (Syn.shift x2))) := by
      have h0 := Prf.wk (ψ := gcd w L2 ≐ one) (Prf.wk (ψ := lt w L2)
        (Prf.wk (ψ := (lt (var 0) (S1 L)).shift) hperm.shift.shift))
      simpa only [Δ, L2, T2, x2, S2, S1, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
        subst_lt, Gcd.subst_gcd, subst_one_local, RationalPermutationSum.subst_permutes,
        subst_pairT, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift,
        Syn.shift_subst, subst_up_shift_eq, subst_up_shift_shift_eq] using h0
    have h1 : Δ ⊢[PRAAx] lt w L2 ⟶ gcd w L2 ≐ one ⟶
        RationalPermutationSum.permutes π σ T2 (pairT w x2) := by
      simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd, subst_one_local,
        RationalPermutationSum.subst_permutes, subst_pairT, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift, subst_inst_succ_id, subst_shift_inst_succ_id, subst_shift2_inst_succ_id] using hp.allE w
    exact (h1.impE hw).impE hcop
  have hact2 : Δ ⊢[PRAAx] unitPermAct F π L2 T2 x2 := by
    simpa only [Δ, L2, T2, x2, S2, S1, Fm.shift, subst_unitPermAct, Syn.shift] using
      hact.shift.shift.wk.wk.wk
  have hsumL : Δ ⊢[PRAAx]
      entry (rationalVectorSum F L2 T2 x2) (rem (w * a) L2) ≐
      RationalFiniteSum.sum (entryAtBody F) T2 (pairT (rem (w * a) L2) x2) := by
    refine rational_vector_sum_at F (entryAtBody F) L2 T2 x2 (pairT (rem (w * a) L2) x2)
      (rem (w * a) L2) hrem_lt ?_
    ipra_enter [_ht] using [subst_entry, subst_inst2, subst_pairT]
    exact entryAtBody_at F _ _ _
  have hsumR : Δ ⊢[PRAAx]
      entry (rationalVectorSum F L2 T2 x2) a ≐
      RationalFiniteSum.sum (entryAtBody F) T2 (pairT a x2) := by
    refine rational_vector_sum_at F (entryAtBody F) L2 T2 x2 (pairT a x2) a ha ?_
    ipra_enter [_ht] using [subst_entry, subst_inst2, subst_pairT]
    exact entryAtBody_at F _ _ _
  have hreidx : Δ ⊢[PRAAx]
      RationalFiniteSum.sum (entryAtBody F) T2 (pairT a x2) ≐
      RationalFiniteSum.sum (entryAtBody F) T2 (pairT (rem (w * a) L2) x2) := by
    refine RationalPermutationSum.sum_eq hperm2 ?_
    unfold RationalPermutationSum.reindexes
    ipra_enter [ht] with [hw, ha, hact2]
      using [subst_inst2, subst_pairT, subst_rem_local, PTm.subst_mul, subst_unitPermAct]
    let S3 (v : PTm (n + 2)) := Syn.subst (fun k => var k.succ) v
    let t : PTm (n + 3) := var 0
    have hcop' : (lt t (S3 T2) :: Δ.map Fm.shift) ⊢[PRAAx] gcd (S3 w) (S3 L2) ≐ one := by
      have h0 : Δ.map Fm.shift ⊢[PRAAx] gcd (S3 w) (S3 L2) ≐ one := by
        simpa only [Fm.shift, Fm.subst_eq, Gcd.subst_gcd, subst_one_local] using hcop.shift
      exact Prf.wk (ψ := lt t (S3 T2)) h0
    refine (entryAtBody_at F (S3 a) (S3 x2) (inst2 π t (pairT (S3 w) (S3 x2)))).eqTrans ?_
    have hm := unitPermAct_at hact2 hw hcop' ht ha
    exact hm.eqSymm.eqTrans (entryAtBody_at F (rem (S3 w * S3 a) (S3 L2)) (S3 x2) t).eqSymm
  simp only [Syn.shift, subst_rationalVectorSum]
  exact rationalEq_of_eq (hsumL.eqTrans (hreidx.eqSymm.eqTrans hsumR.eqSymm))

/-- Row-selected view of a 2-argument family `F(r, pairT g x)` with fixed row `r`,
taking index `g` and parameter `pairT r x`. -/
def rowAt (F : PTm 2) : PTm 2 :=
  inst2 F (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private theorem rowAt_at (F : PTm 2) (r g x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowAt F) g (pairT r x) ≐ inst2 F r (pairT g x) := by
  change Γ ⊢[PRAAx] Syn.subst ![g, pairT r x] (rowAt F) ≐ _
  simp only [rowAt, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 F (fst_pair r x) (congrPairT (.eqRefl g) (snd_pair r x))

/-- Grouped packet row obtained by summing `F(r, pairT g x)` over `r < R`,
taking parameter `px = pairT L (pairT R x)`. -/
def groupedRow (F : PTm 2) : PTm 2 :=
  let L := fstT (var 1)
  let R := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  rationalVectorSum F L R (pairT (var 0) x)

private theorem groupedRow_at (F : PTm 2) (L R x g : PTm n) :
    Γ ⊢[PRAAx] inst2 (groupedRow F) g (pairT L (pairT R x)) ≐
      rationalVectorSum F L R (pairT g x) := by
  let px := pairT L (pairT R x)
  have hL : Γ ⊢[PRAAx] fstT px ≐ L := fst_pair _ _
  have hR : Γ ⊢[PRAAx] fstT (sndT px) ≐ R := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx : Γ ⊢[PRAAx] sndT (sndT px) ≐ x := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![g, px] (groupedRow F) ≐ _
  simp only [groupedRow, subst_rationalVectorSum, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rationalVectorSum F (var 0) (var 1) (pairT (var 2) (var 3)) : PTm 4)
    with [hL, hR, .eqRefl g, hx]
    using [subst_rationalVectorSum, subst_pairT]

private def zeroTermsAll (A : PTm 2) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 A (var 0) (Syn.shift x) ≐ natCode zero)

private theorem subst_zeroTermsAll {k : ℕ} (σ : Fin n → PTm k) (A : PTm 2) (N x : PTm n) :
    (zeroTermsAll A N x).subst σ = zeroTermsAll A (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [zeroTermsAll, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
    subst_lt, subst_inst2, subst_natCode, PTm.subst_zero,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem zeroTermsAll_at {A : PTm 2} {N x i : PTm n}
    (h : Γ ⊢[PRAAx] zeroTermsAll A N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 A i x ≐ natCode zero := by
  have h1 : Γ ⊢[PRAAx] lt i N ⟶ inst2 A i x ≐ natCode zero := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_natCode, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h1.impE hi

private def addTermsAll (A B C : PTm 2) (N x y z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 A (var 0) (Syn.shift x) ≐
      add (inst2 B (var 0) (Syn.shift y)) (inst2 C (var 0) (Syn.shift z)))

private theorem subst_addTermsAll {k : ℕ} (σ : Fin n → PTm k) (A B C : PTm 2) (N x y z : PTm n) :
    (addTermsAll A B C N x y z).subst σ =
      addTermsAll A B C (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ z) := by
  simp only [addTermsAll, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
    subst_lt, subst_inst2, subst_add, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem addTermsAll_at {A B C : PTm 2} {N x y z i : PTm n}
    (h : Γ ⊢[PRAAx] addTermsAll A B C N x y z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 A i x ≐ add (inst2 B i y) (inst2 C i z) := by
  have h1 : Γ ⊢[PRAAx] lt i N ⟶ inst2 A i x ≐ add (inst2 B i y) (inst2 C i z) := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_add,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h1.impE hi

private def rowIdAll (F W : PTm 2) (L R x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
      (rationalProjector (Syn.shift L))
      (inst2 F (var 0) (pairT zero (Syn.shift x))) ≐
    rationalScale (Syn.shift L) (natCode (inst2 W (var 0) (Syn.shift x)))
      (rationalProjector (Syn.shift L)))

private theorem subst_rowIdAll {k : ℕ} (σ : Fin n → PTm k) (F W : PTm 2) (L R x : PTm n) :
    (rowIdAll F W L R x).subst σ =
      rowIdAll F W (Syn.subst σ L) (Syn.subst σ R) (Syn.subst σ x) := by
  simp only [rowIdAll, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
    subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
    subst_inst2, subst_pairT, subst_rationalScale, subst_natCode, PTm.subst_zero,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem rowIdAll_at {F W : PTm 2} {L R x r : PTm n}
    (h : Γ ⊢[PRAAx] rowIdAll F W L R x) (hr : Γ ⊢[PRAAx] lt r R) :
    Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalProjector L) (inst2 F r (pairT zero x)) ≐
      rationalScale L (natCode (inst2 W r x)) (rationalProjector L) := by
  have h1 : Γ ⊢[PRAAx] lt r R ⟶
      rationalProduct (cyclicTensor L) L (rationalProjector L) (inst2 F r (pairT zero x)) ≐
      rationalScale L (natCode (inst2 W r x)) (rationalProjector L) := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rationalProduct,
      subst_cyclicTensor, subst_rationalProjector, subst_inst2, subst_pairT,
      subst_rationalScale, subst_natCode, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE r
  exact h1.impE hr

private def rowUnitInvAll (F : PTm 2) (L R N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    unitInvariantAll (rowAt F) (Syn.shift L) (Syn.shift N) (pairT (var 0) (Syn.shift x)))

private theorem subst_rowUnitInvAll {k : ℕ} (σ : Fin n → PTm k) (F : PTm 2) (L R N x : PTm n) :
    (rowUnitInvAll F L R N x).subst σ =
      rowUnitInvAll F (Syn.subst σ L) (Syn.subst σ R) (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [rowUnitInvAll, Fm.subst_all, Fm.subst_imp, subst_lt, subst_unitInvariantAll,
    subst_pairT, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem rowUnitInvAll_at {F : PTm 2} {L R N x r : PTm n}
    (h : Γ ⊢[PRAAx] rowUnitInvAll F L R N x) (hr : Γ ⊢[PRAAx] lt r R) :
    Γ ⊢[PRAAx] unitInvariantAll (rowAt F) L N (pairT r x) := by
  have h1 : Γ ⊢[PRAAx] lt r R ⟶ unitInvariantAll (rowAt F) L N (pairT r x) := by
    simpa only [Fm.subst_imp, subst_lt, subst_unitInvariantAll, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE r
  exact h1.impE hr

private def rowDiagAll (F W : PTm 2) (L R N m x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
      (rationalProjector (Syn.shift L))
      (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift L) (Syn.shift N)
        (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift x))) ≐
    rationalScale (Syn.shift L) (natCode (Syn.shift m * inst2 W (var 0) (Syn.shift x)))
      (rationalProjector (Syn.shift L)))

private theorem subst_rowDiagAll {k : ℕ} (σ : Fin n → PTm k) (F W : PTm 2) (L R N m x : PTm n) :
    (rowDiagAll F W L R N m x).subst σ =
      rowDiagAll F W (Syn.subst σ L) (Syn.subst σ R) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [rowDiagAll, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
    subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
    subst_cyclicPairingSum, subst_rationalScale, subst_natCode, PTm.subst_mul,
    subst_inst2, subst_pairT, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem rowDiagAll_at {F W : PTm 2} {L R N m x r : PTm n}
    (h : Γ ⊢[PRAAx] rowDiagAll F W L R N m x) (hr : Γ ⊢[PRAAx] lt r R) :
    Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (rowAt F) (rowAt F) L N (pairT r x) (pairT r x)) ≐
      rationalScale L (natCode (m * inst2 W r x)) (rationalProjector L) := by
  have h1 : Γ ⊢[PRAAx] lt r R ⟶
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (rowAt F) (rowAt F) L N (pairT r x) (pairT r x)) ≐
      rationalScale L (natCode (m * inst2 W r x)) (rationalProjector L) := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rationalProduct,
      subst_cyclicTensor, subst_rationalProjector, subst_cyclicPairingSum,
      subst_rationalScale, subst_natCode, PTm.subst_mul, subst_inst2, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE r
  exact h1.impE hr

private def rowOrthAll (F : PTm 2) (L R N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift R)) ⟶
      neg (Syn.shift (var 0) ≐ var 0) ⟶
      rationalProduct (cyclicTensor (Syn.shift (Syn.shift L))) (Syn.shift (Syn.shift L))
        (rationalProjector (Syn.shift (Syn.shift L)))
        (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift N))
          (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x)))
          (pairT (var 0) (Syn.shift (Syn.shift x)))) ≐
      rationalZero (Syn.shift (Syn.shift L))))

private theorem subst_rowOrthAll {k : ℕ} (σ : Fin n → PTm k) (F : PTm 2) (L R N x : PTm n) :
    (rowOrthAll F L R N x).subst σ =
      rowOrthAll F (Syn.subst σ L) (Syn.subst σ R) (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [rowOrthAll, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
    subst_cyclicPairingSum, subst_rationalZero, subst_pairT,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem rowOrthAll_at {F : PTm 2} {L R N x r₁ r₂ : PTm n}
    (h : Γ ⊢[PRAAx] rowOrthAll F L R N x)
    (hr₁ : Γ ⊢[PRAAx] lt r₁ R) (hr₂ : Γ ⊢[PRAAx] lt r₂ R)
    (hne : Γ ⊢[PRAAx] neg (r₁ ≐ r₂)) :
    Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (rowAt F) (rowAt F) L N (pairT r₁ x) (pairT r₂ x)) ≐
      rationalZero L := by
  have h1 : Γ ⊢[PRAAx] lt r₁ R ⟶
      Fm.all (lt (var 0) (Syn.shift R) ⟶
        neg (Syn.shift r₁ ≐ var 0) ⟶
        rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
          (rationalProjector (Syn.shift L))
          (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift L) (Syn.shift N)
            (pairT (Syn.shift r₁) (Syn.shift x)) (pairT (var 0) (Syn.shift x))) ≐
        rationalZero (Syn.shift L)) := by
    simpa only [Fm.subst_all, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
      subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
      subst_cyclicPairingSum, subst_rationalZero, subst_pairT,
      Syn.subst_var, Syn.up_zero, Syn.inst_zero, Syn.subst_up_shift,
      Syn.subst_inst_shift] using h.allE r₁
  have h2 : Γ ⊢[PRAAx] lt r₂ R ⟶ neg (r₁ ≐ r₂) ⟶
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (rowAt F) (rowAt F) L N (pairT r₁ x) (pairT r₂ x)) ≐
      rationalZero L := by
    simpa only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
      subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
      subst_cyclicPairingSum, subst_rationalZero, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using (h1.impE hr₁).allE r₂
  exact (h2.impE hr₂).impE hne

private theorem rsum_zero_terms_prefix (A : PTm 2) {N k x : PTm n}
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐ natCode zero)) :
    Γ ⊢[PRAAx] le k N ⟶ RationalFiniteSum.sum A k x ≐ natCode zero := by
  change Γ ⊢[PRAAx] zeroTermsAll A N x at hz
  ipra_induct k using [Fm.subst_imp, Fm.subst_eq, subst_le,
    RationalFiniteSum.subst_sum, subst_natCode]
  · refine .impI ?_
    exact sum_zero_natCode A x
  · ipra_step [ih] with [hz] using [Fm.subst_imp, Fm.subst_eq, subst_le,
      RationalFiniteSum.subst_sum, subst_natCode, subst_zeroTermsAll]
    ipra_scope j sh Δ0 shifting [x]
    refine .impI ?_
    let N' := sh N
    let Δ := le (succ j) N' :: Δ0
    have hlt_j : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
    have hle_j : Δ ⊢[PRAAx] le j N' := le_trans (le_succ_self j) hlt_j
    have hih' : Δ ⊢[PRAAx] RationalFiniteSum.sum A j x' ≐ natCode zero :=
      (Prf.wk (ψ := le (succ j) N') ih).impE hle_j
    have hterm : Δ ⊢[PRAAx] term A j x' ≐ natCode zero := by
      unfold term
      exact zeroTermsAll_at (Prf.wk (ψ := le (succ j) N') hz) hlt_j
    have hadd0 : Δ ⊢[PRAAx] add (natCode zero) (natCode zero) ≐ natCode zero :=
      (natCode_add zero zero).eqTrans
        (natCode_congr (add_zero zero))
    exact (RationalFiniteSum.sum_succ A j x').eqTrans ((add_congr hih' hterm).eqTrans hadd0)

private theorem rsum_add_terms_prefix (A B C : PTm 2) {N k x y z : PTm n}
    (hadd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐
        add (inst2 B (var 0) (Syn.shift y)) (inst2 C (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] le k N ⟶
      RationalFiniteSum.sum A k x ≐
        add (RationalFiniteSum.sum B k y) (RationalFiniteSum.sum C k z) := by
  change Γ ⊢[PRAAx] addTermsAll A B C N x y z at hadd
  ipra_induct k using [Fm.subst_imp, Fm.subst_eq, subst_le,
    RationalFiniteSum.subst_sum, subst_add]
  · refine .impI ?_
    have hadd0 : (le zero N :: Γ) ⊢[PRAAx] add (natCode zero) (natCode zero) ≐ natCode zero :=
      (natCode_add zero zero).eqTrans
        (natCode_congr (add_zero zero))
    exact (sum_zero_natCode A x).eqTrans
      (hadd0.eqSymm.eqTrans
        (add_congr (sum_zero_natCode B y).eqSymm
          (sum_zero_natCode C z).eqSymm))
  · ipra_step [ih] with [hadd] using [Fm.subst_imp, Fm.subst_eq, subst_le,
      RationalFiniteSum.subst_sum, subst_add, subst_addTermsAll]
    ipra_scope j sh Δ0 shifting [x]
    refine .impI ?_
    let N' := sh N; let y' := sh y; let z' := sh z
    let Δ := le (succ j) N' :: Δ0
    have hlt_j : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
    have hle_j : Δ ⊢[PRAAx] le j N' := le_trans (le_succ_self j) hlt_j
    have hih' : Δ ⊢[PRAAx]
        RationalFiniteSum.sum A j x' ≐
          add (RationalFiniteSum.sum B j y') (RationalFiniteSum.sum C j z') :=
      (Prf.wk (ψ := le (succ j) N') ih).impE hle_j
    have hterm : Δ ⊢[PRAAx]
        term A j x' ≐ add (term B j y') (term C j z') := by
      unfold term
      exact addTermsAll_at (Prf.wk (ψ := le (succ j) N') hadd) hlt_j
    exact (RationalFiniteSum.sum_succ A j x').eqTrans
      ((add_congr hih' hterm).eqTrans
        ((RationalAlgebra.add_shuffle _ _ _ _).eqTrans
          (add_congr (RationalFiniteSum.sum_succ B j y').eqSymm
            (RationalFiniteSum.sum_succ C j z').eqSymm)))

private def prefixGramRightBody (F : PTm 2) : PTm 2 :=
  let L := fstT (var 1)
  let r₁ := fstT (fstT (sndT (var 1)))
  let k₂ := sndT (fstT (sndT (var 1)))
  let x := sndT (sndT (var 1))
  multiply (projectorReadout L (inst2 F r₁ (pairT (var 0) x)))
    (RationalFiniteSum.sum (readoutBody F) k₂ (pairT L (pairT (var 0) x)))

private theorem prefixGramRightBody_at (F : PTm 2) (L r₁ k₂ x g : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixGramRightBody F) g (pairT L (pairT (pairT r₁ k₂) x)) ≐
      multiply (projectorReadout L (inst2 F r₁ (pairT g x)))
        (RationalFiniteSum.sum (readoutBody F) k₂ (pairT L (pairT g x))) := by
  let p := pairT L (pairT (pairT r₁ k₂) x)
  have hL : Γ ⊢[PRAAx] fstT p ≐ L := fst_pair _ _
  have hr₁ : Γ ⊢[PRAAx] fstT (fstT (sndT p)) ≐ r₁ :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hk₂ : Γ ⊢[PRAAx] sndT (fstT (sndT p)) ≐ k₂ :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hx : Γ ⊢[PRAAx] sndT (sndT p) ≐ x := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![g, p] (prefixGramRightBody F) ≐ _
  simp only [prefixGramRightBody, subst_multiply, subst_projectorReadout, subst_inst2,
    RationalFiniteSum.subst_sum, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (multiply (projectorReadout (var 0) (inst2 F (var 1) (pairT (var 2) (var 3))))
      (RationalFiniteSum.sum (readoutBody F) (var 4)
        (pairT (var 0) (pairT (var 2) (var 3)))) : PTm 5)
    with [hL, hr₁, .eqRefl g, hx, hk₂]
    using [subst_multiply, subst_projectorReadout, subst_inst2,
      RationalFiniteSum.subst_sum, subst_pairT]

private def prefixGramLeftBody (F : PTm 2) : PTm 2 :=
  let L := fstT (var 1)
  let k₁ := fstT (fstT (sndT (var 1)))
  let k₂ := sndT (fstT (sndT (var 1)))
  let x := sndT (sndT (var 1))
  multiply
    (RationalFiniteSum.sum (readoutBody F) k₁ (pairT L (pairT (var 0) x)))
    (RationalFiniteSum.sum (readoutBody F) k₂ (pairT L (pairT (var 0) x)))

private theorem prefixGramLeftBody_at (F : PTm 2) (L k₁ k₂ x g : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixGramLeftBody F) g (pairT L (pairT (pairT k₁ k₂) x)) ≐
      multiply
        (RationalFiniteSum.sum (readoutBody F) k₁ (pairT L (pairT g x)))
        (RationalFiniteSum.sum (readoutBody F) k₂ (pairT L (pairT g x))) := by
  let p := pairT L (pairT (pairT k₁ k₂) x)
  have hL : Γ ⊢[PRAAx] fstT p ≐ L := fst_pair _ _
  have hk₁ : Γ ⊢[PRAAx] fstT (fstT (sndT p)) ≐ k₁ :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hk₂ : Γ ⊢[PRAAx] sndT (fstT (sndT p)) ≐ k₂ :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hx : Γ ⊢[PRAAx] sndT (sndT p) ≐ x := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![g, p] (prefixGramLeftBody F) ≐ _
  simp only [prefixGramLeftBody, subst_multiply, RationalFiniteSum.subst_sum,
    subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (multiply
      (RationalFiniteSum.sum (readoutBody F) (var 1)
        (pairT (var 0) (pairT (var 2) (var 3))))
      (RationalFiniteSum.sum (readoutBody F) (var 4)
        (pairT (var 0) (pairT (var 2) (var 3)))) : PTm 5)
    with [hL, hk₁, .eqRefl g, hx, hk₂]
    using [subst_multiply, RationalFiniteSum.subst_sum, subst_pairT]

private theorem add_natCode_zero_right (a : PTm n) (hw : Γ ⊢[PRAAx] wellFormed a) :
    Γ ⊢[PRAAx] add a (natCode zero) ≐ a :=
  (RationalDivision.add_zero_right a).eqTrans (normalize_fixed_point a hw)

/-- Master grouped-packet budget theorem from projected Gram orthogonality
(`single_place_packets.md` line 217): if each row `r < R` is `rationalUnitInvariant L`,
has identity projection `W(r, x) · E_L`, diagonal projected pairing `m · W(r, x) · E_L`,
and vanishes against every distinct row `r₂ ≠ r`, then the grouped row `∑_{r<R} F(r, g)`
is `rationalUnitInvariant L` for all `g < N`, has identity readout `∑_{r<R} W(r, x)`,
and has total scalar Gram sum `m · ∑_{r<R} W(r, x)`. -/
theorem grouped_packet_budget_of_projected_gram (F W : PTm 2) {L R N m x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hinv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      unitInvariantAll (rowAt F) (Syn.shift L) (Syn.shift N) (pairT (var 0) (Syn.shift x))))
    (hid : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
        (rationalProjector (Syn.shift L))
        (inst2 F (var 0) (pairT zero (Syn.shift x))) ≐
      rationalScale (Syn.shift L) (natCode (inst2 W (var 0) (Syn.shift x)))
        (rationalProjector (Syn.shift L))))
    (hdiag : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
        (rationalProjector (Syn.shift L))
        (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift L) (Syn.shift N)
          (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift x))) ≐
      rationalScale (Syn.shift L) (natCode (Syn.shift m * inst2 W (var 0) (Syn.shift x)))
        (rationalProjector (Syn.shift L))))
    (horth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift R)) ⟶
        neg (Syn.shift (var 0) ≐ var 0) ⟶
        rationalProduct (cyclicTensor (Syn.shift (Syn.shift L))) (Syn.shift (Syn.shift L))
          (rationalProjector (Syn.shift (Syn.shift L)))
          (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift N))
            (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x)))
            (pairT (var 0) (Syn.shift (Syn.shift x)))) ≐
        rationalZero (Syn.shift (Syn.shift L))))) :
    let px := pairT L (pairT R x)
    Γ ⊢[PRAAx]
      unitInvariantAll (groupedRow F) L N px ⋏
      (projectorReadout L (inst2 (groupedRow F) zero px) ≐ natCode (ap2 (sumF W) R x)) ⋏
      (readoutGramSum (groupedRow F) (groupedRow F) L N px px ≐
        natCode (m * ap2 (sumF W) R x)) := by
  let px := pairT L (pairT R x)
  change Γ ⊢[PRAAx] rowUnitInvAll F L R N x at hinv
  change Γ ⊢[PRAAx] rowIdAll F W L R x at hid
  change Γ ⊢[PRAAx] rowDiagAll F W L R N m x at hdiag
  change Γ ⊢[PRAAx] rowOrthAll F L R N x at horth
  -- 1. Unit invariance of the grouped row for every g < N
  have hgrp_inv : Γ ⊢[PRAAx] unitInvariantAll (groupedRow F) L N px := by
    unfold unitInvariantAll
    ipra_enter [hg] with [hL, hinv]
      using [subst_inst2, subst_pairT, subst_unitInvariantAll, subst_rowUnitInvAll]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let g : PTm (n + 1) := var 0
    have hrow_inv : (lt g (S N) :: Γ.map Fm.shift) ⊢[PRAAx]
        unitInvariantAll F (S L) (S R) (pairT g (S x)) := by
      unfold unitInvariantAll
      ipra_enter [hr] with [hinv, hg]
        using [subst_unitInvariantAll, subst_pairT, subst_inst2, subst_rowUnitInvAll]
      exact rationalUnitInvariant_congr (rowAt_at F _ _ _)
        (unitInvariantAll_at (rowUnitInvAll_at hinv hr) hg)
    have hsum_inv := rationalVectorSum_unitInvariant F hL hrow_inv
    have hpx : S px = pairT (S L) (pairT (S R) (S x)) := by simp [S, px, subst_pairT]
    have hge := groupedRow_at (Γ := lt g (S N) :: Γ.map Fm.shift) F (S L) (S R) (S x) g
    rw [← hpx] at hge
    exact rationalUnitInvariant_congr hge.eqSymm hsum_inv
  -- 2. Identity readout of the grouped row (prefix induction on k ≤ R)
  have hgrp_id_prefix : Γ ⊢[PRAAx] le R R ⟶
      RationalFiniteSum.sum (readoutBody F) R (pairT L (pairT zero x)) ≐
        natCode (ap2 (sumF W) R x) := by
    have hgen : ∀ (k : PTm n), Γ ⊢[PRAAx] le k R ⟶
        RationalFiniteSum.sum (readoutBody F) k (pairT L (pairT zero x)) ≐
          natCode (ap2 (sumF W) k x) := by
      intro k
      ipra_induct k using [Fm.subst_imp, Fm.subst_eq, subst_le,
        RationalFiniteSum.subst_sum, subst_pairT, subst_natCode, subst_ap2]
      · refine .impI ?_
        exact (sum_zero_natCode _ _).eqTrans
          (natCode_congr (sum_zero W x).eqSymm)
      · ipra_step [ih] with [hL, hid]
          using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_rowIdAll,
            RationalFiniteSum.subst_sum, subst_pairT, subst_natCode, subst_ap2]
        ipra_scope r sh Δ0 shifting [L]
        refine .impI ?_
        let R' := sh R; let x' := sh x
        let Δ := le (succ r) R' :: Δ0
        have hlt_r : Δ ⊢[PRAAx] lt r R' := Prf.hyp0
        have hle_r : Δ ⊢[PRAAx] le r R' := le_trans (le_succ_self r) hlt_r
        have hih' : Δ ⊢[PRAAx]
            RationalFiniteSum.sum (readoutBody F) r (pairT L' (pairT zero x')) ≐
              natCode (ap2 (sumF W) r x') :=
          (Prf.wk (ψ := le (succ r) R') ih).impE hle_r
        have hstep := RationalFiniteSum.sum_succ (Γ := Δ) (readoutBody F) r (pairT L' (pairT zero x'))
        have hrt : Δ ⊢[PRAAx]
            term (readoutBody F) r (pairT L' (pairT zero x')) ≐
              projectorReadout L' (inst2 F r (pairT zero x')) := by
          unfold term
          exact readoutBody_at F L' (pairT zero x') r
        have hrow_id : Δ ⊢[PRAAx]
            rationalProduct (cyclicTensor L') L' (rationalProjector L')
              (inst2 F r (pairT zero x')) ≐
            rationalScale L' (natCode (inst2 W r x')) (rationalProjector L') :=
          rowIdAll_at (Prf.wk (ψ := le (succ r) R') hid) hlt_r
        have hread_r : Δ ⊢[PRAAx]
            projectorReadout L' (inst2 F r (pairT zero x')) ≐ natCode (inst2 W r x') :=
          (projectorReadout_of_proj_eq (Prf.wk (ψ := le (succ r) R') hL) hrow_id).eqTrans
            (recode_natCode_id _)
        have hadd_nat : Δ ⊢[PRAAx]
            add (natCode (ap2 (sumF W) r x')) (natCode (inst2 W r x')) ≐
            natCode (ap2 (sumF W) (succ r) x') :=
          (natCode_add (ap2 (sumF W) r x') (inst2 W r x')).eqTrans
            (natCode_congr (sum_succ' W r x').eqSymm)
        exact hstep.eqTrans ((add_congr hih' (hrt.eqTrans hread_r)).eqTrans hadd_nat)
    exact hgen R
  have hgrp_id : Γ ⊢[PRAAx]
      projectorReadout L (inst2 (groupedRow F) zero px) ≐ natCode (ap2 (sumF W) R x) := by
    have hge : Γ ⊢[PRAAx]
        projectorReadout L (inst2 (groupedRow F) zero px) ≐
          projectorReadout L (rationalVectorSum F L R (pairT zero x)) :=
      projectorReadout_congr (groupedRow_at F L R x zero)
    exact hge.eqTrans ((projectorReadout_vectorSum F (N := R) (x := pairT zero x) hL).eqTrans
      (hgrp_id_prefix.impE (le_refl R)))
  -- 3. Diagonal Gram sum via scalar bilinearity and orthogonality
  have hright_eval : ∀ {m₁ : ℕ} (Δ : List (Fm PTm m₁)) (L₁ R₁ N₁ m₁v x₁ r₁ k₂ : PTm m₁),
      (Δ ⊢[PRAAx] le one L₁) →
      (Δ ⊢[PRAAx] rowUnitInvAll F L₁ R₁ N₁ x₁) →
      (Δ ⊢[PRAAx] rowDiagAll F W L₁ R₁ N₁ m₁v x₁) →
      (Δ ⊢[PRAAx] rowOrthAll F L₁ R₁ N₁ x₁) →
      (Δ ⊢[PRAAx] lt r₁ R₁) →
      (Δ ⊢[PRAAx] le k₂ R₁) →
      (Δ ⊢[PRAAx]
        (lt r₁ k₂ ⟶
          RationalFiniteSum.sum (prefixGramRightBody F) N₁ (pairT L₁ (pairT (pairT r₁ k₂) x₁)) ≐
            natCode (m₁v * inst2 W r₁ x₁)) ⋏
        (le k₂ r₁ ⟶
          RationalFiniteSum.sum (prefixGramRightBody F) N₁ (pairT L₁ (pairT (pairT r₁ k₂) x₁)) ≐
            natCode zero)) := by
    intro m₁ Δ L₁ R₁ N₁ m₁v x₁ r₁ k₂ hL₁ hinv₁ hdiag₁ horth₁ hr₁ hk₂
    have hall : Δ ⊢[PRAAx] le k₂ R₁ ⟶
        (lt r₁ k₂ ⟶
          RationalFiniteSum.sum (prefixGramRightBody F) N₁ (pairT L₁ (pairT (pairT r₁ k₂) x₁)) ≐
            natCode (m₁v * inst2 W r₁ x₁)) ⋏
        (le k₂ r₁ ⟶
          RationalFiniteSum.sum (prefixGramRightBody F) N₁ (pairT L₁ (pairT (pairT r₁ k₂) x₁)) ≐
            natCode zero) := by
      ipra_induct k₂ using [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt,
        RationalFiniteSum.subst_sum, subst_pairT, subst_natCode]
      · refine .impI (.andI (.impI (lt_zero_absurd _ Prf.hyp0)) (.impI ?_))
        refine rsum_zero_terms_prefix (prefixGramRightBody F) ?_ |>.impE (le_refl N₁)
        ipra_enter [_hg] using [subst_inst2, subst_pairT, subst_natCode]
        refine (prefixGramRightBody_at F _ _ _ _ _).eqTrans ?_
        exact (multiply_congr (.eqRefl _) (sum_zero_natCode (readoutBody F) _)).eqTrans
          (RationalDivision.multiply_zero_right _)
      · ipra_step [ih] with [hL₁, hinv₁, hdiag₁, horth₁, hr₁]
          using [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt,
            RationalFiniteSum.subst_sum, subst_pairT, subst_natCode,
            subst_rowUnitInvAll, subst_rowDiagAll, subst_rowOrthAll]
        ipra_scope j sh Δ0 shifting [L₁]
        refine .impI ?_
        let R' := sh R₁; let N' := sh N₁; let m' := sh m₁v; let x' := sh x₁; let r₁' := sh r₁
        let Δj := le (succ j) R' :: Δ0
        have hlt_j : Δj ⊢[PRAAx] lt j R' := Prf.hyp0
        have hle_j : Δj ⊢[PRAAx] le j R' := le_trans (le_succ_self j) hlt_j
        have hih' := (Prf.wk (ψ := le (succ j) R') ih).impE hle_j
        have hstep_sum : Δj ⊢[PRAAx]
            RationalFiniteSum.sum (prefixGramRightBody F) N' (pairT L₁' (pairT (pairT r₁' (succ j)) x')) ≐
            add
              (RationalFiniteSum.sum (prefixGramRightBody F) N' (pairT L₁' (pairT (pairT r₁' j) x')))
              (readoutGramSum (rowAt F) (rowAt F) L₁' N' (pairT r₁' x') (pairT j x')) := by
          refine (rsum_add_terms_prefix (prefixGramRightBody F) (prefixGramRightBody F)
            (readoutGramBody (rowAt F) (rowAt F)) ?_).impE (le_refl N')
          ipra_enter [_hg] using [subst_inst2, subst_add, subst_pairT]
          let S {k : ℕ} (v : PTm k) : PTm (k + 1) := Syn.shift v
          let g : PTm (m₁ + 2) := var 0
          let Δg := lt g (S N') :: Δj.map Fm.shift
          have hl := prefixGramRightBody_at (Γ := Δg) F (S L₁') (S r₁') (succ (S j)) (S x') g
          have hsr := RationalFiniteSum.sum_succ (Γ := Δg) (readoutBody F) (S j)
            (pairT (S L₁') (pairT g (S x')))
          have hrt := readoutBody_at (Γ := Δg) F (S L₁') (pairT g (S x')) (S j)
          have hmul := multiply_add (Γ := Δg)
            (projectorReadout (S L₁') (inst2 F (S r₁') (pairT g (S x'))))
            (RationalFiniteSum.sum (readoutBody F) (S j) (pairT (S L₁') (pairT g (S x'))))
            (term (readoutBody F) (S j) (pairT (S L₁') (pairT g (S x'))))
          have hr1 := prefixGramRightBody_at (Γ := Δg) F (S L₁') (S r₁') (S j) (S x') g
          have hr2 : Δg ⊢[PRAAx]
              inst2 (readoutGramBody (rowAt F) (rowAt F)) g
                (pairT (S L₁') (pairT (pairT (S r₁') (S x')) (pairT (S j) (S x')))) ≐
              multiply (projectorReadout (S L₁') (inst2 F (S r₁') (pairT g (S x'))))
                (projectorReadout (S L₁') (inst2 F (S j) (pairT g (S x')))) :=
            (readoutGramBody_at (Γ := Δg) (rowAt F) (rowAt F) (S L₁')
              (pairT (S r₁') (S x')) (pairT (S j) (S x')) g).eqTrans
              (multiply_congr
                (by ipra_congr (projectorReadout (var 0) (var 1) : PTm 2)
                      with [.eqRefl _, rowAt_at F _ _ _] using [subst_projectorReadout])
                (by ipra_congr (projectorReadout (var 0) (var 1) : PTm 2)
                      with [.eqRefl _, rowAt_at F _ _ _] using [subst_projectorReadout]))
          have hm2 : Δg ⊢[PRAAx]
              multiply (projectorReadout (S L₁') (inst2 F (S r₁') (pairT g (S x'))))
                (term (readoutBody F) (S j) (pairT (S L₁') (pairT g (S x')))) ≐
              multiply (projectorReadout (S L₁') (inst2 F (S r₁') (pairT g (S x'))))
                (projectorReadout (S L₁') (inst2 F (S j) (pairT g (S x')))) :=
            multiply_congr (.eqRefl _) hrt
          exact hl.eqTrans ((multiply_congr (.eqRefl _) hsr).eqTrans
            (hmul.eqTrans (add_congr hr1.eqSymm (hm2.eqTrans hr2.eqSymm))))
        have hL_j : Δj ⊢[PRAAx] le one L₁' := Prf.wk (ψ := le (succ j) R') hL₁
        have hr₁_j : Δj ⊢[PRAAx] lt r₁' R' := Prf.wk (ψ := le (succ j) R') hr₁
        have hinv₁_j : Δj ⊢[PRAAx] rowUnitInvAll F L₁' R' N' x' :=
          Prf.wk (ψ := le (succ j) R') hinv₁
        have hinv_r₁ : Δj ⊢[PRAAx] unitInvariantAll (rowAt F) L₁' N' (pairT r₁' x') :=
          rowUnitInvAll_at hinv₁_j hr₁_j
        have hinv_j : Δj ⊢[PRAAx] unitInvariantAll (rowAt F) L₁' N' (pairT j x') :=
          rowUnitInvAll_at hinv₁_j hlt_j
        refine .orE (eq_or_ne r₁' j) ?_ ?_
        · -- r₁' = j
          have heq : (r₁' ≐ j) :: Δj ⊢[PRAAx] r₁' ≐ j := Prf.hyp0
          have hpre0 := hih'.wk.andE₂.impE (le_congr (.eqRefl j) heq.eqSymm (le_refl (Γ := (r₁' ≐ j) :: Δj) j))
          have hdiag_j : (r₁' ≐ j) :: Δj ⊢[PRAAx]
              readoutGramSum (rowAt F) (rowAt F) L₁' N' (pairT r₁' x') (pairT j x') ≐
                natCode (m' * inst2 W r₁' x') := by
            have hd_raw : (r₁' ≐ j) :: Δj ⊢[PRAAx]
                rationalProduct (cyclicTensor L₁') L₁' (rationalProjector L₁')
                  (cyclicPairingSum (rowAt F) (rowAt F) L₁' N' (pairT r₁' x') (pairT r₁' x')) ≐
                rationalScale L₁' (natCode (m' * inst2 W r₁' x')) (rationalProjector L₁') :=
              rowDiagAll_at (Prf.wk (ψ := r₁' ≐ j) (Prf.wk (ψ := le (succ j) R') hdiag₁)) hr₁_j.wk
            have hself := readoutGramSum_self_eq_nat (rowAt F) (rowAt F)
              hL_j.wk hinv_r₁.wk hinv_r₁.wk hd_raw
            have hcongr : (r₁' ≐ j) :: Δj ⊢[PRAAx]
                readoutGramSum (rowAt F) (rowAt F) L₁' N' (pairT r₁' x') (pairT j x') ≐
                readoutGramSum (rowAt F) (rowAt F) L₁' N' (pairT r₁' x') (pairT r₁' x') := by
              ipra_congr (readoutGramSum (rowAt F) (rowAt F) (var 0) (var 1) (var 2)
                  (pairT (var 3) (var 4)) : PTm 5)
                with [.eqRefl L₁', .eqRefl N', .eqRefl _, heq.eqSymm, .eqRefl x']
                using [subst_readoutGramSum, subst_pairT]
            exact hcongr.eqTrans hself
          have htot := hstep_sum.wk.eqTrans
            ((add_congr hpre0 hdiag_j).eqTrans (RationalDivision.add_zero_left _ |>.eqTrans
              (recode_natCode_id _)))
          refine .andI (.impI htot.wk) (.impI ?_)
          exact .botE _ (lt_irrefl r₁' .bot
            (le_congr (congrSucc heq.eqSymm.wk) (.eqRefl r₁') Prf.hyp0))
        · -- r₁' ≠ j
          have hne : (neg (r₁' ≐ j)) :: Δj ⊢[PRAAx] neg (r₁' ≐ j) := Prf.hyp0
          have horth_raw : (neg (r₁' ≐ j)) :: Δj ⊢[PRAAx]
              rationalProduct (cyclicTensor L₁') L₁' (rationalProjector L₁')
                (cyclicPairingSum (rowAt F) (rowAt F) L₁' N' (pairT r₁' x') (pairT j x')) ≐
              rationalZero L₁' :=
            rowOrthAll_at (Prf.wk (ψ := neg (r₁' ≐ j)) (Prf.wk (ψ := le (succ j) R') horth₁))
              hr₁_j.wk hlt_j.wk hne
          have hg0 := readoutGramSum_orthogonality (rowAt F) (rowAt F)
            hL_j.wk hinv_r₁.wk hinv_j.wk horth_raw
          have htot := hstep_sum.wk.eqTrans
            ((add_congr (.eqRefl _) hg0).eqTrans
              (add_natCode_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _)))
          refine .andI (.impI ?_) (.impI ?_)
          · have hlt_r : lt r₁' (succ j) :: neg (r₁' ≐ j) :: Δj ⊢[PRAAx] lt r₁' j :=
              Order.lt_of_le_of_ne (Order.le_of_lt_succ Prf.hyp0) hne.wk
            exact htot.wk.eqTrans (hih'.wk.wk.andE₁.impE hlt_r)
          · have hle_r : le (succ j) r₁' :: neg (r₁' ≐ j) :: Δj ⊢[PRAAx] le j r₁' :=
              le_trans (le_succ_self j) Prf.hyp0
            exact htot.wk.eqTrans (hih'.wk.wk.andE₂.impE hle_r)
    exact hall.impE hk₂
  have hleft_eval : Γ ⊢[PRAAx] le R R ⟶
      RationalFiniteSum.sum (prefixGramLeftBody F) N (pairT L (pairT (pairT R R) x)) ≐
        natCode (m * ap2 (sumF W) R x) := by
    have hgen : ∀ (k₁ : PTm n), Γ ⊢[PRAAx] le k₁ R ⟶
        RationalFiniteSum.sum (prefixGramLeftBody F) N (pairT L (pairT (pairT k₁ R) x)) ≐
          natCode (m * ap2 (sumF W) k₁ x) := by
      intro k₁
      ipra_induct k₁ using [Fm.subst_imp, Fm.subst_eq, subst_le,
        RationalFiniteSum.subst_sum, subst_pairT, subst_natCode, PTm.subst_mul, subst_ap2]
      · refine .impI ?_
        have h0 : (le zero R :: Γ) ⊢[PRAAx]
            RationalFiniteSum.sum (prefixGramLeftBody F) N (pairT L (pairT (pairT zero R) x)) ≐
              natCode zero := by
          refine (rsum_zero_terms_prefix (prefixGramLeftBody F) ?_).impE (le_refl N)
          ipra_enter [_hg] using [subst_inst2, subst_pairT, subst_natCode]
          refine (prefixGramLeftBody_at F _ _ _ _ _).eqTrans ?_
          exact (multiply_congr (sum_zero_natCode _ _) (.eqRefl _)).eqTrans
            (RationalDivision.multiply_zero_left _)
        exact h0.eqTrans (natCode_congr
          ((congrMul (.eqRefl _) (sum_zero W x)).eqTrans (mul_zero _)).eqSymm)
      · ipra_step [ih] with [hL, hinv, hdiag, horth]
          using [Fm.subst_imp, Fm.subst_eq, subst_le,
            subst_rowUnitInvAll, subst_rowDiagAll, subst_rowOrthAll,
            RationalFiniteSum.subst_sum, subst_pairT, subst_natCode, PTm.subst_mul, subst_ap2]
        ipra_scope j sh Δ0 shifting [L]
        refine .impI ?_
        let R' := sh R; let N' := sh N; let m' := sh m; let x' := sh x
        let Δj := le (succ j) R' :: Δ0
        have hlt_j : Δj ⊢[PRAAx] lt j R' := Prf.hyp0
        have hle_j : Δj ⊢[PRAAx] le j R' := le_trans (le_succ_self j) hlt_j
        have hih' := (Prf.wk (ψ := le (succ j) R') ih).impE hle_j
        have hstep_sum : Δj ⊢[PRAAx]
            RationalFiniteSum.sum (prefixGramLeftBody F) N' (pairT L' (pairT (pairT (succ j) R') x')) ≐
            add
              (RationalFiniteSum.sum (prefixGramLeftBody F) N' (pairT L' (pairT (pairT j R') x')))
              (RationalFiniteSum.sum (prefixGramRightBody F) N' (pairT L' (pairT (pairT j R') x'))) := by
          refine (rsum_add_terms_prefix (prefixGramLeftBody F) (prefixGramLeftBody F)
            (prefixGramRightBody F) ?_).impE (le_refl N')
          ipra_enter [_hg] using [subst_inst2, subst_add, subst_pairT]
          let S {k : ℕ} (v : PTm k) : PTm (k + 1) := Syn.shift v
          let g : PTm (n + 2) := var 0
          let Δg := lt g (S N') :: Δj.map Fm.shift
          have hl := prefixGramLeftBody_at (Γ := Δg) F (S L') (succ (S j)) (S R') (S x') g
          have hsr := RationalFiniteSum.sum_succ (Γ := Δg) (readoutBody F) (S j)
            (pairT (S L') (pairT g (S x')))
          have hrt := readoutBody_at (Γ := Δg) F (S L') (pairT g (S x')) (S j)
          have hmul := multiply_add_right_local (Γ := Δg)
            (RationalFiniteSum.sum (readoutBody F) (S j) (pairT (S L') (pairT g (S x'))))
            (term (readoutBody F) (S j) (pairT (S L') (pairT g (S x'))))
            (RationalFiniteSum.sum (readoutBody F) (S R') (pairT (S L') (pairT g (S x'))))
          have hr1 := prefixGramLeftBody_at (Γ := Δg) F (S L') (S j) (S R') (S x') g
          have hr2 := prefixGramRightBody_at (Γ := Δg) F (S L') (S j) (S R') (S x') g
          have hm2 := multiply_congr hrt
            (.eqRefl (RationalFiniteSum.sum (readoutBody F) (S R') (pairT (S L') (pairT g (S x')))))
          exact hl.eqTrans ((multiply_congr hsr (.eqRefl _)).eqTrans
            (hmul.eqTrans (add_congr hr1.eqSymm (hm2.eqTrans hr2.eqSymm))))
        have hright_j := (hright_eval Δj L' R' N' m' x' j R'
          (Prf.wk (ψ := le (succ j) R') hL)
          (Prf.wk (ψ := le (succ j) R') hinv)
          (Prf.wk (ψ := le (succ j) R') hdiag)
          (Prf.wk (ψ := le (succ j) R') horth)
          hlt_j (le_refl R')).andE₁.impE hlt_j
        have hadd_nat : Δj ⊢[PRAAx]
            add (natCode (m' * ap2 (sumF W) j x')) (natCode (m' * inst2 W j x')) ≐
              natCode (m' * ap2 (sumF W) (succ j) x') :=
          (natCode_add _ _).eqTrans
            (natCode_congr
              ((mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) (sum_succ' W j x').eqSymm)))
        exact hstep_sum.eqTrans ((add_congr hih' hright_j).eqTrans hadd_nat)
    exact hgen R
  have hgrp_gram : Γ ⊢[PRAAx]
      readoutGramSum (groupedRow F) (groupedRow F) L N px px ≐
        natCode (m * ap2 (sumF W) R x) := by
    have hext : Γ ⊢[PRAAx]
        readoutGramSum (groupedRow F) (groupedRow F) L N px px ≐
          RationalFiniteSum.sum (prefixGramLeftBody F) N (pairT L (pairT (pairT R R) x)) := by
      unfold readoutGramSum
      refine RationalFiniteSum.sum_ext _ _ _ _ _ ?_
      unfold RationalFiniteSum.termwiseEq
      ipra_enter [hg] with [hL] using [subst_inst2, subst_pairT]
      let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
      let g : PTm (n + 1) := var 0
      have hpx : S px = pairT (S L) (pairT (S R) (S x)) := by simp [S, px, subst_pairT]
      have hread_g : (lt g (S N) :: Γ.map Fm.shift) ⊢[PRAAx]
          projectorReadout (S L) (inst2 (groupedRow F) g (S px)) ≐
            RationalFiniteSum.sum (readoutBody F) (S R) (pairT (S L) (pairT g (S x))) := by
        rw [hpx]
        exact (projectorReadout_congr (groupedRow_at F (S L) (S R) (S x) g)).eqTrans
          (projectorReadout_vectorSum F (N := S R) (x := pairT g (S x)) hL)
      have hread_g' : (lt g (S N) :: Γ.map Fm.shift) ⊢[PRAAx]
          projectorReadout (S L) (inst2 (groupedRow F) g (pairT (S L) (pairT (S R) (S x)))) ≐
            RationalFiniteSum.sum (readoutBody F) (S R) (pairT (S L) (pairT g (S x))) := by
        have ht := hread_g
        rwa [hpx] at ht
      have hterm_eq : (lt g (S N) :: Γ.map Fm.shift) ⊢[PRAAx]
          term (readoutGramBody (groupedRow F) (groupedRow F)) g (pairT (S L) (pairT (S px) (S px))) ≐
            term (prefixGramLeftBody F) g (pairT (S L) (pairT (pairT (S R) (S R)) (S x))) := by
        unfold term
        rw [hpx]
        exact (readoutGramBody_at (groupedRow F) (groupedRow F) (S L)
            (pairT (S L) (pairT (S R) (S x))) (pairT (S L) (pairT (S R) (S x))) g).eqTrans
          ((multiply_congr hread_g' hread_g').eqTrans
            (prefixGramLeftBody_at F (S L) (S R) (S R) (S x) g).eqSymm)
      exact rationalEq_of_eq hterm_eq
    exact hext.eqTrans (hleft_eval.impE (le_refl R))
  exact Prf.andI hgrp_inv (Prf.andI hgrp_id hgrp_gram)

#print axioms projector_scale_cancel
#print axioms projectorReadout_of_proj_eq
#print axioms projectorReadout_zero
#print axioms projectorReadout_add
#print axioms projectorReadout_scale
#print axioms projectorReadout_conjugate_unitInvariant
#print axioms projector_unitInvariant_pairing
#print axioms projectorReadout_unitInvariant_pairing
#print axioms rational_sum_squares_zero_at
#print axioms rationalAdd_unitInvariant
#print axioms rationalScale_unitInvariant
#print axioms rationalVectorSum_unitInvariant
#print axioms projectorReadout_vectorSum
#print axioms cyclicPairingSum_mul_projector
#print axioms readoutGramSum_eq_of_proj_eq
#print axioms readoutGramSum_orthogonality
#print axioms readoutGramSum_self_eq_nat
#print axioms readout_eq_of_same_projected_pairing
#print axioms dilate_frobOrbitVec
#print axioms dilate_embed_frobOrbitVec
#print axioms multiFrobOrbitProd_zero
#print axioms multiFrobOrbitProd_succ
#print axioms dilate_multiFrobOrbitProd
#print axioms rationalVectorSum_unitInvariant_of_perm
#print axioms grouped_packet_budget_of_projected_gram

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
