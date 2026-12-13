import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedHenselLift
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-!
# P-adic Convergence and Integrality of Coded Hensel Iteration

Establishes that the coded all-prime Hensel lift from `SpreadCodedHenselLift` preserves entrywise
`p`-integrality at arbitrary spread rank `N`, achieves quadratic `p`-adic defect decay
`m * 2^k` (with extra 2-adic factors `+ 2` on the pulled form defect and `+ 1` on Cauchy steps),
and yields a `p`-adically Cauchy sequence staying congruent to the initial chart `F mod p^m`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHenselConvergence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalHorner (qzero qadd qmul canonical qadd_canonical
  represents represents_congr qadd_represents ofGaussian_represents subst_qmul)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalConjugation (point)
open RationalGaussianEmbedding (native)
open GaussianRationalReciprocal (power)
open ComplexLogarithmRemainder (re im oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add re_one im_one)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same row subst_same chain flip read assoc)
open SpreadCodedMatrixAlgebra (matAdd matSub matScale matId canonicalCells subst_canonicalCells
  matAdd_at matSub_at matScale_at rightMap_canonical matSub_congr matScale_congr
  rightMap_sub_right rightMap_scale_right rightMap_id_right canonical_of_same same_refl
  subst_matAdd subst_matSub subst_matScale subst_matId)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedHermitianNewton (qtwo qthree qfour quad cubic subst_qtwo subst_qthree subst_qfour)
open SpreadCodedPAdicIntegrality (qDivisible qIntegral subst_qDivisible subst_qIntegral
  qDivisible_congr qDivisible_congr_exp qDivisible_mono qDivisible_of_represents
  qDivisible_qzero qIntegral_qone qDivisible_qadd qDivisible_qnegative qDivisible_qmul
  qDivisible_power matDivisibleRow subst_matDivisibleRow matDivisible matIntegral matDivisibleBit
  subst_matDivisible subst_matIntegral subst_matDivisibleBit matDivisible_of_bit
  bit_of_matDivisible matDivisible_at matDivisible_congr_exp matDivisible_of_same
  matDivisible_mono matDivisible_matSub matDivisible_matScale matIntegral_rightMap
  matIntegral_matId)
open SpreadCodedHenselLift (henselCorrect henselNextDefect henselF henselE henselC
  subst_henselF subst_henselE subst_henselC
  henselF_zero henselE_zero henselC_zero henselF_succ henselE_succ henselC_succ
  coded_hensel_iterate)
open GaussianScalarColumnSelection (cell_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_of_eq {T T' M N : PTm n} (h : Γ ⊢[PRAAx] T ≐ T') :
    Γ ⊢[PRAAx] same T T' M N := by
  unfold same row
  ipra_enter [hi, hj] with [h]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

private theorem qsub_sub_mul_left (f a x : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub f (qmul a x)) f ≐ qmul (qnegative a) x := by
  ipra_gauss_eq

private theorem qsub_add_cancel_mul (g a x : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd g (qmul a x)) g ≐ qmul a x := by
  ipra_gauss_eq

private theorem qsub_triangle (x y z : PTm n) :
    Γ ⊢[PRAAx] qsub x z ≐ qadd (qsub x y) (qsub y z) := by
  ipra_gauss_eq

private theorem qsub_refl_zero (x : PTm n) :
    Γ ⊢[PRAAx] qsub x x ≐ qzero := by
  ipra_gauss_eq

private theorem henselF_congr_k {A F E c N k k' : PTm n} (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] henselF A F E c N k ≐ henselF A F E c N k' := by
  ipra_congr (henselF (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl A, .eqRefl F, .eqRefl E, .eqRefl c, .eqRefl N, hk] using [subst_henselF]

/-! ## Scalar `p`-Integrality and 2-Adic Factor Theorems -/

theorem qIntegral_qtwo (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (qtwo : PTm n) := by
  have h1 := qIntegral_qone p hp
  have h2 : Γ ⊢[PRAAx] qtwo ≐ qadd qone qone := by unfold qtwo; ipra_gauss_eq
  exact qDivisible_congr p zero h2.eqSymm (qDivisible_qadd hp h1 h1)

theorem qIntegral_qthree (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (qthree : PTm n) := by
  have h2 := qIntegral_qtwo p hp
  have h1 := qIntegral_qone p hp
  have h3 : Γ ⊢[PRAAx] qthree ≐ qadd qtwo qone := by unfold qthree qtwo; ipra_gauss_eq
  exact qDivisible_congr p zero h3.eqSymm (qDivisible_qadd hp h2 h1)

theorem qIntegral_qfour (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (qfour : PTm n) := by
  have h2 := qIntegral_qtwo p hp
  have h4 : Γ ⊢[PRAAx] qfour ≐ qadd qtwo qtwo := by unfold qfour qtwo; ipra_gauss_eq
  exact qDivisible_congr p zero h4.eqSymm (qDivisible_qadd hp h2 h2)

theorem qDivisible_two_qtwo : Γ ⊢[PRAAx] qDivisible two one (qtwo : PTm n) := by
  have hp2 : Γ ⊢[PRAAx] prime (two : PTm n) := prime_two
  have hone := not_dvd_one hp2.andE₁
  have hcanon : Γ ⊢[PRAAx] canonical (qtwo : PTm n) := by
    unfold qtwo
    exact qadd_canonical _ _
  have hrep1 : Γ ⊢[PRAAx] represents (qone : PTm n) oneCode one :=
    ofGaussian_represents _ one (le_refl one)
  have hadd : Γ ⊢[PRAAx]
      represents (qtwo : PTm n) (ComplexLogarithmRemainder.add oneCode oneCode) one := by
    change Γ ⊢[PRAAx] represents (qadd GaussianRationalReciprocal.qone GaussianRationalReciprocal.qone) _ _
    exact qadd_represents _ _ _ _ one (le_refl one) hrep1 hrep1
  have heq : Γ ⊢[PRAAx]
      GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add oneCode oneCode) (native (ZT.ofNat two)) := by
    apply equal_of_values <;>
      simp [re_add, im_add, re_one, im_one, native, eval_re_code, eval_im_code, ZT.toZ_ofNat]
  have hrep : Γ ⊢[PRAAx] represents (qtwo : PTm n) (native (ZT.ofNat two)) one :=
    represents_congr (.eqRefl qtwo) heq (.eqRefl one) hadd
  have hre : Γ ⊢[PRAAx] ZT.eq (re (native (ZT.ofNat two))) (ZT.ofNat two) := by
    apply ZT.derive; simp [native, eval_re_code, ZT.toZ_ofNat]
  have him : Γ ⊢[PRAAx] ZT.eq (im (native (ZT.ofNat two))) (ZT.ofNat zero) := by
    apply ZT.derive; simp [native, eval_im_code, ZT.toZ_ofNat]
  have hdiv_re : Γ ⊢[PRAAx] dvd (pw two one) (zabs (re (native (ZT.ofNat two)))) := by
    have hz := (zabs_congr (ZT.toZ_eq hre)).eqTrans (Foundations.GapDecision.zabs_ofNat two)
    exact dvd_congr_left (pw_one two).eqSymm (dvd_congr hz.eqSymm (dvd_self one))
  have hdiv_im : Γ ⊢[PRAAx] dvd (pw two one) (zabs (im (native (ZT.ofNat two)))) := by
    have hz := (zabs_congr (ZT.toZ_eq him)).eqTrans (Foundations.GapDecision.zabs_ofNat zero)
    exact dvd_congr_left (pw_one two).eqSymm (dvd_congr hz.eqSymm (dvd_zero one))
  exact qDivisible_of_represents hp2 hcanon (le_refl one) hone hdiv_re hdiv_im hrep

theorem qDivisible_two_qfour : Γ ⊢[PRAAx] qDivisible two two (qfour : PTm n) := by
  have hp2 : Γ ⊢[PRAAx] prime (two : PTm n) := prime_two
  have h4 : Γ ⊢[PRAAx] qfour ≐ qmul qtwo qtwo := by unfold qfour qtwo; ipra_gauss_eq
  have hm := qDivisible_qmul hp2 (qDivisible_two_qtwo (Γ := Γ)) (qDivisible_two_qtwo (Γ := Γ))
  exact qDivisible_congr two two h4.eqSymm
    (qDivisible_congr_exp two (qmul qtwo qtwo) (by ipra_ring : Γ ⊢[PRAAx] one + one ≐ two) hm)

/-! ## Stepwise & Iterated `p`-Integrality Preservation -/

theorem henselCorrect_integral {p A E F c N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] matIntegral p A N N) (hE : Γ ⊢[PRAAx] matIntegral p E N N)
    (hF : Γ ⊢[PRAAx] matIntegral p F N N) (hc : Γ ⊢[PRAAx] qIntegral p c) :
    Γ ⊢[PRAAx] matIntegral p (henselCorrect A E F c N) N N := by
  have hAE : Γ ⊢[PRAAx] matIntegral p (rightMap A E N N N) N N := matIntegral_rightMap hp hA hE
  have hFAE : Γ ⊢[PRAAx] matIntegral p (rightMap F (rightMap A E N N N) N N N) N N :=
    matIntegral_rightMap hp hF hAE
  have h2c : Γ ⊢[PRAAx] qIntegral p (qmul qtwo c) :=
    qDivisible_congr_exp p (qmul qtwo c) (zero_add zero) (qDivisible_qmul hp (qIntegral_qtwo p hp) hc)
  have hSc : Γ ⊢[PRAAx]
      matIntegral p (matScale (qmul qtwo c) (rightMap F (rightMap A E N N N) N N N) N N) N N :=
    matDivisible_congr_exp (zero_add zero) (matDivisible_matScale hp h2c hFAE)
  have hs : Γ ⊢[PRAAx]
      same (henselCorrect A E F c N)
        (matSub (rightMap F (matId N) N N N)
          (rightMap F (matScale (qmul qtwo c) (rightMap A E N N N) N N) N N N) N N) N N :=
    rightMap_sub_right F (matId N) (matScale (qmul qtwo c) (rightMap A E N N N) N N) N N N
  have hR1 : Γ ⊢[PRAAx]
      matIntegral p (matSub (rightMap F (matId N) N N N)
        (rightMap F (matScale (qmul qtwo c) (rightMap A E N N N) N N) N N N) N N) N N := by
    have hFid := matIntegral_rightMap hp hF (matIntegral_matId p N hp)
    have hFSc := matDivisible_of_same
      (rightMap_scale_right (qmul qtwo c) F (rightMap A E N N N) N N N) hSc
    exact matDivisible_matSub hp hFid hFSc
  exact matDivisible_of_same hs hR1

theorem henselNextDefect_integral {p A E c N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] matIntegral p A N N) (hE : Γ ⊢[PRAAx] matIntegral p E N N)
    (hc : Γ ⊢[PRAAx] qIntegral p c) :
    Γ ⊢[PRAAx] matIntegral p (henselNextDefect A E c N) N N := by
  have hEA : Γ ⊢[PRAAx] matIntegral p (rightMap E A N N N) N N := matIntegral_rightMap hp hE hA
  have hQ : Γ ⊢[PRAAx] matIntegral p (quad A E N) N N :=
    matDivisible_of_same (flip (assoc E A E N N N N)) (matIntegral_rightMap hp hEA hE)
  have hCub : Γ ⊢[PRAAx] matIntegral p (cubic A E N) N N :=
    matDivisible_of_same (flip (assoc E A (quad A E N) N N N N)) (matIntegral_rightMap hp hEA hQ)
  have h4c : Γ ⊢[PRAAx] qIntegral p (qmul qfour c) :=
    qDivisible_congr_exp p (qmul qfour c) (zero_add zero) (qDivisible_qmul hp (qIntegral_qfour p hp) hc)
  have hT1 : Γ ⊢[PRAAx] matIntegral p (matScale (qmul qfour c) (cubic A E N) N N) N N :=
    matDivisible_congr_exp (zero_add zero) (matDivisible_matScale hp h4c hCub)
  have hT2 : Γ ⊢[PRAAx] matIntegral p (matScale qthree (quad A E N) N N) N N :=
    matDivisible_congr_exp (zero_add zero) (matDivisible_matScale hp (qIntegral_qthree p hp) hQ)
  exact matDivisible_matSub hp hT1 hT2

private def henselIntInv (p A F E c N k : PTm n) : Fm PTm n :=
  matDivisibleBit p zero (henselF A F E c N k) N N ≐ one ⋏
  (matDivisibleBit p zero (henselE A F E c N k) N N ≐ one ⋏
   qIntegral p (henselC A F E c N k))

ipra_subst henselIntInv
  [subst_matDivisibleBit, PTm.subst_zero, subst_henselF, subst_henselE, subst_qIntegral, subst_henselC]

private theorem henselIntInv_QF (p A F E c N k : PTm n) : (henselIntInv p A F E c N k).QF :=
  ⟨trivial, ⟨trivial, SpreadCodedPAdicIntegrality.qDivisible_QF _ _ _⟩⟩

theorem coded_hensel_integral {p A F E c N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] matIntegral p A N N) (hE : Γ ⊢[PRAAx] matIntegral p E N N)
    (hF : Γ ⊢[PRAAx] matIntegral p F N N) (hc : Γ ⊢[PRAAx] qIntegral p c)
    (k : PTm n) :
    Γ ⊢[PRAAx] matIntegral p (henselF A F E c N k) N N ⋏
      matIntegral p (henselE A F E c N k) N N := by
  have hp_sh : Γ.map Fm.shift ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Fm.shift, subst_prime, Syn.shift] using hp.shift
  have hA_sh : Γ.map Fm.shift ⊢[PRAAx] matIntegral (Syn.shift p) (Syn.shift A) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_matIntegral, Syn.shift] using hA.shift
  have all : Γ ⊢[PRAAx] .all
      (henselIntInv (Syn.shift p) (Syn.shift A) (Syn.shift F) (Syn.shift E)
        (Syn.shift c) (Syn.shift N) (var 0)) := by
    ipra_qfind (henselIntInv_QF _ _ _ _ _ _ _) [subst_henselIntInv]
    · have hF0 := matDivisible_of_same (same_of_eq (henselF_zero A F E c N)) hF
      have hE0 := matDivisible_of_same (same_of_eq (henselE_zero A F E c N)) hE
      have hc0 := qDivisible_congr p zero (henselC_zero A F E c N).eqSymm hc
      exact .andI (bit_of_matDivisible hF0) (.andI (bit_of_matDivisible hE0) hc0)
    · have hF_k := matDivisible_of_bit (Γ := henselIntInv (Syn.shift p) (Syn.shift A) (Syn.shift F)
        (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift) Prf.hyp0.andE₁
      have hE_k := matDivisible_of_bit (Γ := henselIntInv (Syn.shift p) (Syn.shift A) (Syn.shift F)
        (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift) Prf.hyp0.andE₂.andE₁
      have hc_k : (henselIntInv (Syn.shift p) (Syn.shift A) (Syn.shift F)
          (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
          qIntegral (Syn.shift p) (henselC (Syn.shift A) (Syn.shift F) (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0)) :=
        Prf.hyp0.andE₂.andE₂
      have hF1 := matDivisible_of_same
        (same_of_eq (henselF_succ (Syn.shift A) (Syn.shift F) (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0)))
        (henselCorrect_integral hp_sh.wk hA_sh.wk hE_k hF_k hc_k)
      have hE1 := matDivisible_of_same
        (same_of_eq (henselE_succ (Syn.shift A) (Syn.shift F) (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0)))
        (henselNextDefect_integral hp_sh.wk hA_sh.wk hE_k hc_k)
      have hc1 := qDivisible_congr (Syn.shift p) zero (henselC_succ _ _ _ _ _ _).eqSymm
        (qDivisible_congr_exp (Syn.shift p) _ (zero_add zero) (qDivisible_qmul hp_sh.wk hc_k hc_k))
      exact .andI (bit_of_matDivisible hF1) (.andI (bit_of_matDivisible hE1) hc1)
  have hk : Γ ⊢[PRAAx] henselIntInv p A F E c N k := by
    ipra_simpa_inst [subst_henselIntInv] using all.allE k
  exact .andI (matDivisible_of_bit hk.andE₁) (matDivisible_of_bit hk.andE₂.andE₁)

/-! ## Canonicality and Cauchy Difference Estimates -/

theorem henselF_canonical {A F E c N : PTm n} (hF : Γ ⊢[PRAAx] canonicalCells F N N) (k : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (henselF A F E c N k) N N := by
  refine .orE (zero_or_succ k) ?_ ?_
  · exact canonical_of_same
      (same_of_eq ((henselF_congr_k Prf.hyp0).eqTrans (henselF_zero A F E c N))) hF.wk
  · exact canonical_of_same
      (same_of_eq ((henselF_congr_k Prf.hyp0).eqTrans (henselF_succ A F E c N (pred k))))
      (rightMap_canonical _ _ _ _ _)

theorem henselCorrect_diff_same {A E F c N : PTm n}
    (hFcan : Γ ⊢[PRAAx] canonicalCells F N N) :
    Γ ⊢[PRAAx]
      same (matSub (henselCorrect A E F c N) F N N)
        (matScale (qnegative (qmul qtwo c)) (rightMap F (rightMap A E N N N) N N N) N N) N N := by
  let X := rightMap F (rightMap A E N N N) N N N
  have hs0 := rightMap_sub_right (Γ := Γ) F (matId N) (matScale (qmul qtwo c) (rightMap A E N N N) N N) N N N
  have hs1 := rightMap_id_right F N N hFcan
  have hs2 := rightMap_scale_right (Γ := Γ) (qmul qtwo c) F (rightMap A E N N N) N N N
  have hH : Γ ⊢[PRAAx] same (henselCorrect A E F c N) (matSub F (matScale (qmul qtwo c) X N N) N N) N N :=
    chain hs0 (matSub_congr hs1 hs2)
  have hDiff : Γ ⊢[PRAAx]
      same (matSub (henselCorrect A E F c N) F N N)
        (matSub (matSub F (matScale (qmul qtwo c) X N N) N N) F N N) N N :=
    matSub_congr hH (same_refl F N N)
  have hSimpl : Γ ⊢[PRAAx]
      same (matSub (matSub F (matScale (qmul qtwo c) X N N) N N) F N N)
        (matScale (qnegative (qmul qtwo c)) X N N) N N := by
    unfold same row
    ipra_enter [hi, hj] using [subst_matSub, subst_matScale]
    refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans ?_
    refine (qsub_congr ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
      (qsub_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ hi hj))) (.eqRefl _)).eqTrans ?_
    exact (qsub_sub_mul_left _ _ _).eqTrans (matScale_at _ _ _ _ _ _ hi hj).eqSymm
  exact chain hDiff hSimpl

private theorem matSub_matAdd_scale_same (G c E N : PTm n) :
    Γ ⊢[PRAAx] same (matSub (matAdd G (matScale c E N N) N N) G N N) (matScale c E N N) N N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_matSub, subst_matAdd, subst_matScale]
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (qsub_congr ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    (qadd_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ hi hj))) (.eqRefl _)).eqTrans ?_
  exact (qsub_add_cancel_mul _ _ _).eqTrans (matScale_at _ _ _ _ _ _ hi hj).eqSymm

private theorem coded_hensel_lift_core {p e4 e2 G' A G F E δ c N m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (he4 : Γ ⊢[PRAAx] qDivisible p e4 (qfour : PTm n))
    (he2 : Γ ⊢[PRAAx] qDivisible p e2 (qtwo : PTm n))
    (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hAint : Γ ⊢[PRAAx] matIntegral p A N N) (hEint : Γ ⊢[PRAAx] matIntegral p E N N)
    (hFint : Γ ⊢[PRAAx] matIntegral p F N N) (hδint : Γ ⊢[PRAAx] qIntegral p δ)
    (hcdiv : Γ ⊢[PRAAx] qDivisible p m c)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ) (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx]
      matDivisible p (e4 + m * pw two k) (matSub (pull G' (henselF A F E c N k) N) G N N) N N ⋏
      (matDivisible p (e2 + m * pw two k)
        (matSub (henselF A F E c N (succ k)) (henselF A F E c N k) N N) N N ⋏
       (matIntegral p (henselF A F E c N k) N N ⋏ matIntegral p (henselE A F E c N k) N N)) := by
  have hcint : Γ ⊢[PRAAx] qIntegral p c := qDivisible_mono hp (zero_le m) hcdiv
  have hIter := coded_hensel_iterate hE hA hδ hc hAG hGA hF k
  have hInt := coded_hensel_integral hp hAint hEint hFint hcint k
  have hFk_int := hInt.andE₁
  have hEk_int := hInt.andE₂
  have hPowC : Γ ⊢[PRAAx] henselC A F E c N k ≐ power c (pw two k) := hIter.andE₂.andE₂
  have hPowDiv : Γ ⊢[PRAAx] qDivisible p (m * pw two k) (power c (pw two k)) :=
    qDivisible_power (pw two k) hp hcdiv
  have hCoeff1 : Γ ⊢[PRAAx]
      qDivisible p (e4 + m * pw two k) (qmul (qmul qfour δ) (power c (pw two k))) :=
    qDivisible_congr_exp p (qmul (qmul qfour δ) (power c (pw two k)))
      (by ipra_ring : Γ ⊢[PRAAx] (e4 + zero) + m * pw two k ≐ e4 + m * pw two k)
      (qDivisible_qmul hp (qDivisible_qmul hp he4 hδint) hPowDiv)
  have hPullDiff : Γ ⊢[PRAAx]
      matDivisible p (e4 + m * pw two k) (matSub (pull G' (henselF A F E c N k) N) G N N) N N := by
    have hSame := chain (matSub_congr hIter.andE₁ (same_refl G N N))
      (matSub_matAdd_scale_same G (qmul (qmul qfour δ) (power c (pw two k))) (henselE A F E c N k) N)
    exact matDivisible_of_same hSame
      (matDivisible_congr_exp (add_zero (e4 + m * pw two k))
        (matDivisible_matScale hp hCoeff1 hEk_int))
  have hFk_can := henselF_canonical (A := A) (F := F) (E := E) (c := c) hFcan k
  have hStepSame := chain
    (matSub_congr (same_of_eq (henselF_succ A F E c N k)) (same_refl (henselF A F E c N k) N N))
    (henselCorrect_diff_same (A := A) (E := henselE A F E c N k) (c := henselC A F E c N k) hFk_can)
  have hCkDiv : Γ ⊢[PRAAx] qDivisible p (m * pw two k) (henselC A F E c N k) :=
    qDivisible_congr p (m * pw two k) hPowC.eqSymm hPowDiv
  have hNegCoeff : Γ ⊢[PRAAx]
      qDivisible p (e2 + m * pw two k) (qnegative (qmul qtwo (henselC A F E c N k))) :=
    qDivisible_qnegative hp (qDivisible_qmul hp he2 hCkDiv)
  have hProdInt : Γ ⊢[PRAAx]
      matIntegral p (rightMap (henselF A F E c N k) (rightMap A (henselE A F E c N k) N N N) N N N) N N :=
    matIntegral_rightMap hp hFk_int (matIntegral_rightMap hp hAint hEk_int)
  have hCauchy : Γ ⊢[PRAAx]
      matDivisible p (e2 + m * pw two k)
        (matSub (henselF A F E c N (succ k)) (henselF A F E c N k) N N) N N :=
    matDivisible_of_same hStepSame
      (matDivisible_congr_exp (add_zero (e2 + m * pw two k))
        (matDivisible_matScale hp hNegCoeff hProdInt))
  exact .andI hPullDiff (.andI hCauchy (.andI hFk_int hEk_int))

theorem coded_hensel_padic_lift {p G' A G F E δ c N m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hAint : Γ ⊢[PRAAx] matIntegral p A N N) (hEint : Γ ⊢[PRAAx] matIntegral p E N N)
    (hFint : Γ ⊢[PRAAx] matIntegral p F N N) (hδint : Γ ⊢[PRAAx] qIntegral p δ)
    (hcdiv : Γ ⊢[PRAAx] qDivisible p m c)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ) (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx]
      matDivisible p (m * pw two k) (matSub (pull G' (henselF A F E c N k) N) G N N) N N ⋏
      (matDivisible p (m * pw two k)
        (matSub (henselF A F E c N (succ k)) (henselF A F E c N k) N N) N N ⋏
       (matIntegral p (henselF A F E c N k) N N ⋏ matIntegral p (henselE A F E c N k) N N)) := by
  have h := coded_hensel_lift_core hp (qIntegral_qfour p hp) (qIntegral_qtwo p hp)
    hFcan hAint hEint hFint hδint hcdiv hE hA hδ hc hAG hGA hF k
  exact .andI (matDivisible_congr_exp (zero_add _) h.andE₁)
    (.andI (matDivisible_congr_exp (zero_add _) h.andE₂.andE₁) h.andE₂.andE₂)

theorem coded_hensel_two_adic_lift {G' A G F E δ c N m : PTm n}
    (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hAint : Γ ⊢[PRAAx] matIntegral two A N N) (hEint : Γ ⊢[PRAAx] matIntegral two E N N)
    (hFint : Γ ⊢[PRAAx] matIntegral two F N N) (hδint : Γ ⊢[PRAAx] qIntegral two δ)
    (hcdiv : Γ ⊢[PRAAx] qDivisible two m c)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ) (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx]
      matDivisible two (two + m * pw two k) (matSub (pull G' (henselF A F E c N k) N) G N N) N N ⋏
      (matDivisible two (one + m * pw two k)
        (matSub (henselF A F E c N (succ k)) (henselF A F E c N k) N N) N N ⋏
       (matIntegral two (henselF A F E c N k) N N ⋏ matIntegral two (henselE A F E c N k) N N)) :=
  coded_hensel_lift_core prime_two qDivisible_two_qfour qDivisible_two_qtwo
    hFcan hAint hEint hFint hδint hcdiv hE hA hδ hc hAG hGA hF k

private theorem matDivisible_refl_sub (p k A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matDivisible p k (matSub A A M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp] using [subst_prime, subst_matSub]
  exact qDivisible_congr _ _ ((matSub_at _ _ _ _ _ _ hi hj).eqTrans (qsub_refl_zero _)).eqSymm
    (qDivisible_qzero _ _ hp)

private theorem matDivisible_triangle {p k A B C M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h1 : Γ ⊢[PRAAx] matDivisible p k (matSub A B M N) M N)
    (h2 : Γ ⊢[PRAAx] matDivisible p k (matSub B C M N) M N) :
    Γ ⊢[PRAAx] matDivisible p k (matSub A C M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, h1, h2] using [subst_prime, subst_matDivisible, subst_matSub]
  refine qDivisible_congr _ _ ?_
    (qDivisible_qadd hp (matDivisible_at h1 hi hj) (matDivisible_at h2 hi hj))
  exact ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_triangle _ _ _).eqTrans
      (qadd_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm
        (matSub_at _ _ _ _ _ _ hi hj).eqSymm))).eqSymm

private def henselInitBit (p m A F E c N k : PTm n) : Fm PTm n :=
  matDivisibleBit p m (matSub (henselF A F E c N k) F N N) N N ≐ one

ipra_subst henselInitBit [subst_matDivisibleBit, subst_matSub, subst_henselF]

private theorem henselInitBit_QF (p m A F E c N k : PTm n) : (henselInitBit p m A F E c N k).QF :=
  trivial

private theorem coded_hensel_congruent_init_core {p e4 e2 G' A G F E δ c N m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (he4 : Γ ⊢[PRAAx] qDivisible p e4 (qfour : PTm n))
    (he2 : Γ ⊢[PRAAx] qDivisible p e2 (qtwo : PTm n))
    (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hAint : Γ ⊢[PRAAx] matIntegral p A N N) (hEint : Γ ⊢[PRAAx] matIntegral p E N N)
    (hFint : Γ ⊢[PRAAx] matIntegral p F N N) (hδint : Γ ⊢[PRAAx] qIntegral p δ)
    (hcdiv : Γ ⊢[PRAAx] qDivisible p m c)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ) (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx] matDivisible p (e2 + m) (matSub (henselF A F E c N k) F N N) N N := by
  have hp_sh : Γ.map Fm.shift ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Fm.shift, subst_prime, Syn.shift] using hp.shift
  have he4_sh : Γ.map Fm.shift ⊢[PRAAx] qDivisible (Syn.shift p) (Syn.shift e4) (qfour : PTm (n + 1)) := by
    simpa only [Fm.shift, subst_qDivisible, subst_qfour, Syn.shift] using he4.shift
  have he2_sh : Γ.map Fm.shift ⊢[PRAAx] qDivisible (Syn.shift p) (Syn.shift e2) (qtwo : PTm (n + 1)) := by
    simpa only [Fm.shift, subst_qDivisible, subst_qtwo, Syn.shift] using he2.shift
  have hFcan_sh : Γ.map Fm.shift ⊢[PRAAx] canonicalCells (Syn.shift F) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_canonicalCells, Syn.shift] using hFcan.shift
  have hAint_sh : Γ.map Fm.shift ⊢[PRAAx] matIntegral (Syn.shift p) (Syn.shift A) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_matIntegral, Syn.shift] using hAint.shift
  have hEint_sh : Γ.map Fm.shift ⊢[PRAAx] matIntegral (Syn.shift p) (Syn.shift E) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_matIntegral, Syn.shift] using hEint.shift
  have hFint_sh : Γ.map Fm.shift ⊢[PRAAx] matIntegral (Syn.shift p) (Syn.shift F) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_matIntegral, Syn.shift] using hFint.shift
  have hδint_sh : Γ.map Fm.shift ⊢[PRAAx] qIntegral (Syn.shift p) (Syn.shift δ) := by
    simpa only [Fm.shift, subst_qIntegral, Syn.shift] using hδint.shift
  have hcdiv_sh : Γ.map Fm.shift ⊢[PRAAx] qDivisible (Syn.shift p) (Syn.shift m) (Syn.shift c) := by
    simpa only [Fm.shift, subst_qDivisible, Syn.shift] using hcdiv.shift
  have hE_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (adjoint (Syn.shift E) (Syn.shift N) (Syn.shift N)) (Syn.shift E) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_same, subst_adjoint, Syn.shift] using hE.shift
  have hA_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (adjoint (Syn.shift A) (Syn.shift N) (Syn.shift N)) (Syn.shift A) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_same, subst_adjoint, Syn.shift] using hA.shift
  have hδ_sh : Γ.map Fm.shift ⊢[PRAAx] point (Syn.shift δ) ≐ Syn.shift δ := by
    simpa [Fm.shift, Syn.shift, GaussianRationalConjugation.subst_point] using hδ.shift
  have hc_sh : Γ.map Fm.shift ⊢[PRAAx] point (Syn.shift c) ≐ Syn.shift c := by
    simpa [Fm.shift, Syn.shift, GaussianRationalConjugation.subst_point] using hc.shift
  have hAG_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (rightMap (Syn.shift A) (Syn.shift G) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matScale (Syn.shift δ) (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N)) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_same, subst_rightMap, subst_matScale, subst_matId, Syn.shift] using hAG.shift
  have hGA_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (rightMap (Syn.shift G) (Syn.shift A) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matScale (Syn.shift δ) (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N)) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_same, subst_rightMap, subst_matScale, subst_matId, Syn.shift] using hGA.shift
  have hF_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (pull (Syn.shift G') (Syn.shift F) (Syn.shift N))
        (matAdd (Syn.shift G) (matScale (qmul (qmul qfour (Syn.shift δ)) (Syn.shift c)) (Syn.shift E)
          (Syn.shift N) (Syn.shift N)) (Syn.shift N) (Syn.shift N)) (Syn.shift N) (Syn.shift N) := by
    simpa only [Fm.shift, subst_same, subst_pull, subst_matAdd, subst_matScale, subst_qmul,
      subst_qfour, Syn.shift] using hF.shift
  have all : Γ ⊢[PRAAx] .all
      (henselInitBit (Syn.shift p) (Syn.shift (e2 + m)) (Syn.shift A) (Syn.shift F)
        (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0)) := by
    ipra_qfind (henselInitBit_QF _ _ _ _ _ _ _ _) [subst_henselInitBit]
    · exact bit_of_matDivisible (matDivisible_of_same
        (matSub_congr (same_of_eq (henselF_zero A F E c N)) (same_refl F N N))
        (matDivisible_refl_sub p (e2 + m) F N N hp))
    · have hStep0 := (coded_hensel_lift_core hp_sh he4_sh he2_sh hFcan_sh
        hAint_sh hEint_sh hFint_sh hδint_sh hcdiv_sh hE_sh hA_sh hδ_sh
        hc_sh hAG_sh hGA_sh hF_sh (var 0)).andE₂.andE₁
      have hle0 : Γ.map Fm.shift ⊢[PRAAx]
          le (Syn.shift (e2 + m)) (Syn.shift e2 + Syn.shift m * pw two (var 0)) := by
        simpa only [Syn.shift, PTm.subst_add] using
          Common.add_le_add (le_refl (Syn.shift e2))
            (le_congr (by ipra_ring : Γ.map Fm.shift ⊢[PRAAx] Syn.shift m * one ≐ Syn.shift m)
              (.eqRefl _)
              (Common.mul_le_mul (le_refl (Syn.shift m)) (pw_one_le (le_succ_self one) (var 0))))
      have hStep' := matDivisible_mono hp_sh hle0 hStep0
      have hPrev := matDivisible_of_bit (Γ := henselInitBit (Syn.shift p) (Syn.shift (e2 + m))
        (Syn.shift A) (Syn.shift F) (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift)
        Prf.hyp0
      exact bit_of_matDivisible (matDivisible_triangle hp_sh.wk hStep'.wk hPrev)
  have hk : Γ ⊢[PRAAx] henselInitBit p (e2 + m) A F E c N k := by
    ipra_simpa_inst [subst_henselInitBit] using all.allE k
  exact matDivisible_of_bit hk

theorem coded_hensel_congruent_init {p G' A G F E δ c N m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hAint : Γ ⊢[PRAAx] matIntegral p A N N) (hEint : Γ ⊢[PRAAx] matIntegral p E N N)
    (hFint : Γ ⊢[PRAAx] matIntegral p F N N) (hδint : Γ ⊢[PRAAx] qIntegral p δ)
    (hcdiv : Γ ⊢[PRAAx] qDivisible p m c)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ) (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx] matDivisible p m (matSub (henselF A F E c N k) F N N) N N :=
  matDivisible_congr_exp (zero_add m)
    (coded_hensel_congruent_init_core hp (qIntegral_qfour p hp) (qIntegral_qtwo p hp)
      hFcan hAint hEint hFint hδint hcdiv hE hA hδ hc hAG hGA hF k)

theorem coded_hensel_two_adic_congruent_init {G' A G F E δ c N m : PTm n}
    (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hAint : Γ ⊢[PRAAx] matIntegral two A N N) (hEint : Γ ⊢[PRAAx] matIntegral two E N N)
    (hFint : Γ ⊢[PRAAx] matIntegral two F N N) (hδint : Γ ⊢[PRAAx] qIntegral two δ)
    (hcdiv : Γ ⊢[PRAAx] qDivisible two m c)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ) (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx] matDivisible two (one + m) (matSub (henselF A F E c N k) F N N) N N :=
  coded_hensel_congruent_init_core prime_two qDivisible_two_qfour qDivisible_two_qtwo
    hFcan hAint hEint hFint hδint hcdiv hE hA hδ hc hAG hGA hF k

#print axioms coded_hensel_integral
#print axioms coded_hensel_padic_lift
#print axioms coded_hensel_two_adic_lift
#print axioms coded_hensel_congruent_init

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHenselConvergence
