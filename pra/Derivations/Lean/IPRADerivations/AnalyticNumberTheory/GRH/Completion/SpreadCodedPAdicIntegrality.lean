import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-! Variable-rank `p`-adic integrality and `p^k`-divisibility for coded
Gaussian rational numbers and matrices at arbitrary prime `p : PTm n`
(including `p = 2`). Includes QF bit reflection (`matDivisibleBit`) and
closure under addition, negation, multiplication, powers, finite sums,
conjugation, `rightMap`, `adjoint`, and `pull`. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedPAdicIntegrality

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' eq_of_dvd' dvd_trans' dvd_add' dvd_sub' dvd_mul' gcd_greatest')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul val_zero_of_not_dvd not_dvd_one)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (le_val_of_dvd dvd_of_le_val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_dvd_pw)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (pos_mul')
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalNormalForm
  (wellFormed denominator_positive absolute_scale_right subst_wellFormed normalize_well_formed)
open RationalIntegerNormalization
  (normalize divisor divisor_positive reduced_numerator_identity reduced_denominator_identity
   normalize_preserves_value)
open RationalArithmetic
  (add multiply negative productDenominator product_denominator_positive
   add_guard multiply_guard negative_guard)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner
  (qzero qadd qmul represents canonical canonical_pair qadd_canonical qmul_canonical
   subst_qzero subst_qadd subst_qmul)
open GaussianRationalSyntheticDivision (qzero_canonical qone_canonical qmul_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMetric (qnegative qsub subst_qnegative subst_qsub)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalReciprocal (power powerF power_zero power_succ subst_power qone subst_qone)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianTranslatedNonconstant (recode subst_recode)
open ComplexLogarithmRemainder (re im)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read subst_same subst_row)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId matAdd_at matSub_at matScale_at matId_at
   subst_matAdd subst_matSub subst_matScale subst_matId)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-! ## Scalar `p`-Divisibility Helpers -/

def sDivisible (p k x : PTm n) : Fm PTm n :=
  integral p x ⋏ dvd (pw p k) (zabs (numeratorOf x))

@[simp] theorem subst_sDivisible {l : ℕ} (σ : Fin n → PTm l) (p k x : PTm n) :
    Fm.subst (sDivisible p k x) σ =
      sDivisible (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ x) := by
  simp only [sDivisible, Fm.subst_and, subst_integral, dvd, Fm.subst_eq, subst_ap2,
    Foundations.GapDecision.subst_zabs, subst_numeratorOf, PTm.subst_zero]

theorem sDivisible_QF (p k x : PTm n) : (sDivisible p k x).QF := by
  simp [sDivisible, integral, dvd, neg, Fm.QF]

theorem sDivisible_congr_all {p p' k k' x y : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hk : Γ ⊢[PRAAx] k ≐ k') (hx : Γ ⊢[PRAAx] x ≐ y)
    (h : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p' k' y := by
  have e := Prf.eqSubst (sDivisible (var 0) (var 1) (var 2) : Fm PTm 3)
    ![p, k, x] ![p', k', y]
    (fun i => by fin_cases i <;> first | exact hp | exact hk | exact hx)
    (by simpa only [subst_sDivisible, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h)
  simpa only [subst_sDivisible, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using e

theorem sDivisible_congr (p k : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y)
    (hx : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p k y :=
  sDivisible_congr_all (.eqRefl p) (.eqRefl k) h hx

theorem sDivisible_congr_exp (p : PTm n) {k k' : PTm n} (x : PTm n) (h : Γ ⊢[PRAAx] k ≐ k')
    (hx : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p k' x :=
  sDivisible_congr_all (.eqRefl p) h (.eqRefl x) hx

private theorem dvd_pw_cancel_of_not_dvd {p k g m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hg : Γ ⊢[PRAAx] g ≐ succ (pred g))
    (hnd : Γ ⊢[PRAAx] neg (dvd p g)) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (g * m)) :
    Γ ⊢[PRAAx] dvd (pw p k) m := by
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  refine .orE (zero_or_succ m) ?_ ?_
  · exact dvd_of_eq' (pw_pos' (Common.pos_of_two_le hp2) k).wk (w := zero)
      (Prf.hyp0.eqTrans (mul_zero _).eqSymm)
  · have hk : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le k (val p (g * m)) :=
      le_val_of_dvd hp2.wk (pos_mul' hg.wk Prf.hyp0) hdvd.wk
    have hmul : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] val p (g * m) ≐ val p g + val p m :=
      val_mul hp.wk hg.wk Prf.hyp0
    have hvg : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] val p g ≐ zero :=
      val_zero_of_not_dvd hp2.wk hg.wk hnd.wk
    have hval : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le k (val p m) :=
      le_congr (.eqRefl _) (hmul.eqTrans ((congrAdd hvg (.eqRefl _)).eqTrans (zero_add _))) hk
    exact dvd_of_le_val hp2.wk hval

private theorem zabs_neg_nat (c : PTm n) : Γ ⊢[PRAAx] zabs (-(ZT.ofNat c)) ≐ c :=
  (congrAdd (zero_monus c) (monus_zero c)).eqTrans (zero_add c)

private theorem zabs_neg (a : ZT n) : Γ ⊢[PRAAx] zabs (-a) ≐ zabs a := by
  change Γ ⊢[PRAAx] monus a.neg a.pos + monus a.pos a.neg ≐ monus a.pos a.neg + monus a.neg a.pos
  exact add_comm _ _

private theorem zabs_of_le_neg_pos {a : ZT n} (h : Γ ⊢[PRAAx] le a.neg a.pos) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat (zabs a)) := by
  have hn : Γ ⊢[PRAAx] monus a.neg a.pos ≐ zero := h
  have hp : Γ ⊢[PRAAx] a.pos ≐ a.neg + monus a.pos a.neg := eq_add_of_le h
  have hz : Γ ⊢[PRAAx] zabs a ≐ monus a.pos a.neg :=
    (congrAdd (.eqRefl _) hn).eqTrans (add_zero _)
  apply ZT.derive
  simp only [ZT.toZ_ofNat]
  rw [natEq hz]
  have e := natEq hp
  simp only [Q.mk_add, map_add] at e
  simp only [ZT.toZ]
  linear_combination e

private theorem zabs_of_le_pos_neg {a : ZT n} (h : Γ ⊢[PRAAx] le a.pos a.neg) :
    Γ ⊢[PRAAx] ZT.eq a (-(ZT.ofNat (zabs a))) := by
  have e := zabs_of_le_neg_pos (a := -a) h
  apply ZT.derive
  have h1 := ZT.toZ_eq e
  have h2 := natEq (zabs_neg (Γ := Γ) a)
  simp only [ZT.toZ_neg, ZT.toZ_ofNat] at h1 ⊢
  rw [← h2]
  linear_combination -h1

private theorem dvd_zabs_diff {d x y : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hx : Γ ⊢[PRAAx] dvd d x) (hy : Γ ⊢[PRAAx] dvd d y)
    {u : ZT n} (hu : Γ ⊢[PRAAx] ZT.eq u ⟨x, y⟩) :
    Γ ⊢[PRAAx] dvd d (zabs u) := by
  refine .orE (le_total y x) ?_ ?_
  · let c := monus x y
    have hle : ((le y x) :: Γ) ⊢[PRAAx] x ≐ y + c := eq_add_of_le Prf.hyp0
    have hz : ((le y x) :: Γ) ⊢[PRAAx] zabs u ≐ c := by
      have eu : ZT.toZ ((le y x) :: Γ) u = ZT.toZ ((le y x) :: Γ) (ZT.ofNat c) := by
        rw [ZT.toZ_eq hu.wk]
        simp only [ZT.toZ_ofNat]
        dsimp only [ZT.toZ]
        rw [natEq hle]
        simp only [Q.mk_add, map_add]
        ring
      exact (zabs_congr eu).eqTrans (zabs_ofNat c)
    exact dvd_congr hz.eqSymm (dvd_sub' hd.wk (dvd_congr (hle.eqTrans (add_comm y c)) hx.wk) hy.wk)
  · let c := monus y x
    have hle : ((le x y) :: Γ) ⊢[PRAAx] y ≐ x + c := eq_add_of_le Prf.hyp0
    have hz : ((le x y) :: Γ) ⊢[PRAAx] zabs u ≐ c := by
      have eu : ZT.toZ ((le x y) :: Γ) u = ZT.toZ ((le x y) :: Γ) (-(ZT.ofNat c)) := by
        rw [ZT.toZ_eq hu.wk]
        simp only [ZT.toZ_neg, ZT.toZ_ofNat]
        dsimp only [ZT.toZ]
        rw [natEq hle]
        simp only [Q.mk_add, map_add]
        ring
      exact (zabs_congr eu).eqTrans (zabs_neg_nat c)
    exact dvd_congr hz.eqSymm (dvd_sub' hd.wk (dvd_congr (hle.eqTrans (add_comm x c)) hy.wk) hx.wk)

private theorem dvd_zabs_sum_pos {d x y : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hx : Γ ⊢[PRAAx] dvd d x) (hy : Γ ⊢[PRAAx] dvd d y)
    {u : ZT n} (hu : Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat (x + y))) :
    Γ ⊢[PRAAx] dvd d (zabs u) :=
  dvd_congr ((zabs_congr (ZT.toZ_eq hu)).eqTrans (zabs_ofNat (x + y))).eqSymm (dvd_add' hd hx hy)

private theorem dvd_zabs_sum_neg {d x y : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hx : Γ ⊢[PRAAx] dvd d x) (hy : Γ ⊢[PRAAx] dvd d y)
    {u : ZT n} (hu : Γ ⊢[PRAAx] ZT.eq u (-(ZT.ofNat (x + y)))) :
    Γ ⊢[PRAAx] dvd d (zabs u) :=
  dvd_congr ((zabs_congr (ZT.toZ_eq hu)).eqTrans (zabs_neg_nat (x + y))).eqSymm (dvd_add' hd hx hy)

private theorem dvd_zabs_add {d : PTm n} {a b : ZT n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ha : Γ ⊢[PRAAx] dvd d (zabs a)) (hb : Γ ⊢[PRAAx] dvd d (zabs b)) :
    Γ ⊢[PRAAx] dvd d (zabs (a + b)) := by
  refine .orE (le_total a.neg a.pos) ?_ ?_
  · refine .orE (le_total b.neg b.pos) ?_ ?_
    · refine dvd_zabs_sum_pos hd.wk.wk ha.wk.wk hb.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.neg b.pos :: le a.neg a.pos :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.neg b.pos :: le a.neg a.pos :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_ofNat, Q.mk_add, map_add]
    · refine dvd_zabs_diff hd.wk.wk ha.wk.wk hb.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.pos b.neg :: le a.neg a.pos :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.pos b.neg :: le a.neg a.pos :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_neg, ZT.toZ_ofNat]
      dsimp only [ZT.toZ]
      ring
  · refine .orE (le_total b.neg b.pos) ?_ ?_
    · refine dvd_zabs_diff hd.wk.wk hb.wk.wk ha.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.neg b.pos :: le a.pos a.neg :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.neg b.pos :: le a.pos a.neg :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_neg, ZT.toZ_ofNat]
      dsimp only [ZT.toZ]
      ring
    · refine dvd_zabs_sum_neg hd.wk.wk ha.wk.wk hb.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.pos b.neg :: le a.pos a.neg :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.pos b.neg :: le a.pos a.neg :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_add, map_add]
      ring

/-! ## Scalar `p`-Divisibility Closure -/

theorem sDivisible_mono {p j k x : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hx : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p j x :=
  .andI hx.andE₁
    (dvd_trans' (pw_pos' (Common.pos_of_two_le hp.andE₁) j)
      (pw_pos' (Common.pos_of_two_le hp.andE₁) k) (pw_dvd_pw hp.andE₁ hjk) hx.andE₂)

theorem sDivisible_zero_exp {p x : PTm n} (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] sDivisible p zero x :=
  .andI hx ((congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _))

theorem sDivisible_of_represents {p k x D : PTm n} {a : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] wellFormed x)
    (hD : Γ ⊢[PRAAx] le one D) (hnd : Γ ⊢[PRAAx] neg (dvd p D))
    (hk : Γ ⊢[PRAAx] dvd (pw p k) (zabs a))
    (hrep : Γ ⊢[PRAAx] RationalArithmetic.represents x a D) :
    Γ ⊢[PRAAx] sDivisible p k x := by
  let X := zabs (numeratorOf x)
  let E := denominatorOf x
  have hpPos : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le hp.andE₁
  have cross : Γ ⊢[PRAAx] zabs a * E ≐ D * X :=
    (absolute_scale_right a E).eqSymm.eqTrans
      ((zabs_congr (ZT.toZ_eq hrep)).eqTrans
        ((absolute_scale_right (numeratorOf x) D).eqTrans (mul_comm X D)))
  have hInt : Γ ⊢[PRAAx] integral p x := by
    refine .impI ?_
    have hpd : (dvd p E :: Γ) ⊢[PRAAx] dvd p (D * X) :=
      dvd_congr cross.wk (dvd_congr (mul_comm _ _) (dvd_mul' hpPos.wk (zabs a) Prf.hyp0))
    refine .orE (euclid_lemma_at hp.wk hpd) (.botE _ (.impE hnd.wk.wk Prf.hyp0)) ?_
    have hgcd : (dvd p X :: dvd p E :: Γ) ⊢[PRAAx] gcd X E ≐ one := hw.andE₂.andE₂.wk.wk
    have hdiv : (dvd p X :: dvd p E :: Γ) ⊢[PRAAx] dvd p (gcd X E) :=
      gcd_greatest' hpPos.wk.wk Prf.hyp0 Prf.hyp0.wk
    exact .botE _ (.impE (not_dvd_one hp.andE₁.wk.wk) (dvd_congr hgcd hdiv))
  have hProd : Γ ⊢[PRAAx] dvd (pw p k) (D * X) :=
    dvd_congr cross (dvd_mul' (pw_pos' hpPos k) E hk)
  exact .andI hInt (dvd_pw_cancel_of_not_dvd hp (Common.pos_of_one_le hD) hnd hProd)

theorem sDivisible_normalize {p k D : PTm n} {a : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hnd : Γ ⊢[PRAAx] neg (dvd p D))
    (hk : Γ ⊢[PRAAx] dvd (pw p k) (zabs a)) :
    Γ ⊢[PRAAx] sDivisible p k (normalize a D) :=
  sDivisible_of_represents hp (normalize_well_formed a D hD) hD hnd hk
    (normalize_preserves_value a D hD)

private theorem prod_den_not_dvd {p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] neg (dvd p (productDenominator x y)) :=
  .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hx.wk.wk Prf.hyp0) (.impE hy.wk.wk Prf.hyp0))

theorem sDivisible_add {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p k a) (hb : Γ ⊢[PRAAx] sDivisible p k b) :
    Γ ⊢[PRAAx] sDivisible p k (add a b) := by
  have hpPos := pw_pos' (Common.pos_of_two_le hp.andE₁) k
  have hnd := prod_den_not_dvd hp ha.andE₁ hb.andE₁
  have ht1 : Γ ⊢[PRAAx] dvd (pw p k) (zabs (numeratorOf a * ZT.ofNat (denominatorOf b))) :=
    dvd_congr (Foundations.GapDecision.zabs_mul _ _).eqSymm
      (dvd_mul' hpPos (zabs (ZT.ofNat (denominatorOf b))) ha.andE₂)
  have ht2 : Γ ⊢[PRAAx] dvd (pw p k) (zabs (numeratorOf b * ZT.ofNat (denominatorOf a))) :=
    dvd_congr (Foundations.GapDecision.zabs_mul _ _).eqSymm
      (dvd_mul' hpPos (zabs (ZT.ofNat (denominatorOf a))) hb.andE₂)
  have hnum := dvd_zabs_add hpPos ht1 ht2
  exact sDivisible_of_represents hp (add_guard a b) (product_denominator_positive a b) hnd hnum
    (RationalArithmetic.add_value a b)

theorem sDivisible_negative {p k a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p k a) :
    Γ ⊢[PRAAx] sDivisible p k (negative a) :=
  sDivisible_of_represents hp (negative_guard a) (denominator_positive a) ha.andE₁
    (dvd_congr (zabs_neg (numeratorOf a)).eqSymm ha.andE₂)
    (RationalArithmetic.negative_value a)

private theorem dvd_mul_mul' {a b x y : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h₁ : Γ ⊢[PRAAx] dvd a x) (h₂ : Γ ⊢[PRAAx] dvd b y) :
    Γ ⊢[PRAAx] dvd (a * b) (x * y) := by
  refine dvd_of_eq' (pos_mul' ha hb) (w := quo x a * quo y b) ?_
  exact (congrMul (eq_of_dvd' ha h₁) (eq_of_dvd' hb h₂)).eqTrans (by ipra_ring)

theorem sDivisible_multiply {p j k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p j a) (hb : Γ ⊢[PRAAx] sDivisible p k b) :
    Γ ⊢[PRAAx] sDivisible p (j + k) (multiply a b) := by
  have hpPos := Common.pos_of_two_le hp.andE₁
  have hnd := prod_den_not_dvd hp ha.andE₁ hb.andE₁
  have hdvd : Γ ⊢[PRAAx] dvd (pw p j * pw p k) (zabs (numeratorOf a * numeratorOf b)) := by
    refine dvd_congr (Foundations.GapDecision.zabs_mul (numeratorOf a) (numeratorOf b)).eqSymm ?_
    exact dvd_mul_mul' (pw_pos' hpPos j) (pw_pos' hpPos k) ha.andE₂ hb.andE₂
  have hk : Γ ⊢[PRAAx] dvd (pw p (j + k)) (zabs (numeratorOf a * numeratorOf b)) :=
    dvd_congr_left (pw_add p j k).eqSymm hdvd
  exact sDivisible_of_represents hp (multiply_guard a b) (product_denominator_positive a b) hnd hk
    (RationalArithmetic.multiply_value a b)

/-! ## Gaussian Rational `p`-Divisibility -/

def qDivisible (p k q : PTm n) : Fm PTm n :=
  sDivisible p k (fstT q) ⋏ sDivisible p k (sndT q)

def qIntegral (p q : PTm n) : Fm PTm n := qDivisible p zero q

@[simp] theorem subst_qDivisible {l : ℕ} (σ : Fin n → PTm l) (p k q : PTm n) :
    Fm.subst (qDivisible p k q) σ =
      qDivisible (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ q) := by
  simp only [qDivisible, Fm.subst_and, subst_sDivisible, subst_fstT, subst_sndT]

@[simp] theorem subst_qIntegral {l : ℕ} (σ : Fin n → PTm l) (p q : PTm n) :
    Fm.subst (qIntegral p q) σ = qIntegral (Syn.subst σ p) (Syn.subst σ q) := by
  simp only [qIntegral, subst_qDivisible, PTm.subst_zero]

theorem qDivisible_QF (p k q : PTm n) : (qDivisible p k q).QF :=
  ⟨sDivisible_QF _ _ _, sDivisible_QF _ _ _⟩

theorem qIntegral_QF (p q : PTm n) : (qIntegral p q).QF := qDivisible_QF _ _ _

theorem qDivisible_congr (p k : PTm n) {q r : PTm n} (h : Γ ⊢[PRAAx] q ≐ r)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p k r :=
  .andI (sDivisible_congr p k (congrFst h) hq.andE₁)
    (sDivisible_congr p k (congrSnd h) hq.andE₂)

theorem qIntegral_congr (p : PTm n) {q r : PTm n} (h : Γ ⊢[PRAAx] q ≐ r)
    (hq : Γ ⊢[PRAAx] qIntegral p q) : Γ ⊢[PRAAx] qIntegral p r :=
  qDivisible_congr p zero h hq

theorem qDivisible_congr_exp (p : PTm n) {k k' : PTm n} (q : PTm n) (h : Γ ⊢[PRAAx] k ≐ k')
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p k' q :=
  .andI (sDivisible_congr_exp p (fstT q) h hq.andE₁)
    (sDivisible_congr_exp p (sndT q) h hq.andE₂)

theorem qDivisible_congr_prime {p p' : PTm n} (k q : PTm n) (h : Γ ⊢[PRAAx] p ≐ p')
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p' k q :=
  .andI (sDivisible_congr_all h (.eqRefl k) (.eqRefl (fstT q)) hq.andE₁)
    (sDivisible_congr_all h (.eqRefl k) (.eqRefl (sndT q)) hq.andE₂)

theorem qDivisible_mono {p j k q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p j q :=
  .andI (sDivisible_mono hp hjk hq.andE₁) (sDivisible_mono hp hjk hq.andE₂)

theorem qDivisible_of_represents {p k q a D : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hcan : Γ ⊢[PRAAx] canonical q)
    (hD : Γ ⊢[PRAAx] le one D) (hnd : Γ ⊢[PRAAx] neg (dvd p D))
    (hre : Γ ⊢[PRAAx] dvd (pw p k) (zabs (re a)))
    (him : Γ ⊢[PRAAx] dvd (pw p k) (zabs (im a)))
    (hrep : Γ ⊢[PRAAx] represents q a D) :
    Γ ⊢[PRAAx] qDivisible p k q :=
  .andI
    (sDivisible_of_represents hp hcan.andE₂.andE₁ hD hnd hre hrep.andE₁)
    (sDivisible_of_represents hp hcan.andE₂.andE₂ hD hnd him hrep.andE₂)

theorem qDivisible_qzero (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qDivisible p k (qzero : PTm n) := by
  have hpPos := pw_pos' (Common.pos_of_two_le hp.andE₁) k
  have hzero : Γ ⊢[PRAAx] dvd (pw p k) zero := dvd_of_eq' hpPos (w := zero) (mul_zero _).eqSymm
  have hre : Γ ⊢[PRAAx]
      dvd (pw p k) (zabs (re (ComplexLogarithmRemainder.zeroCode : PTm n))) :=
    dvd_congr
      ((zabs_congr (ComplexLogarithmRemainder.eval_re_code (Γ := Γ) (ZT.ofNat zero) (ZT.ofNat zero))).eqTrans
        (zabs_ofNat zero)).eqSymm hzero
  have him : Γ ⊢[PRAAx]
      dvd (pw p k) (zabs (im (ComplexLogarithmRemainder.zeroCode : PTm n))) :=
    dvd_congr
      ((zabs_congr (ComplexLogarithmRemainder.eval_im_code (Γ := Γ) (ZT.ofNat zero) (ZT.ofNat zero))).eqTrans
        (zabs_ofNat zero)).eqSymm hzero
  exact qDivisible_of_represents hp qzero_canonical (le_refl one) (not_dvd_one hp.andE₁)
    hre him (GaussianRationalHorner.zero_represents one)

theorem qIntegral_qone (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (qone : PTm n) := by
  have hone := not_dvd_one hp.andE₁
  have hz0 : Γ ⊢[PRAAx]
      dvd (pw p zero) (zabs (re (ComplexLogarithmRemainder.oneCode : PTm n))) :=
    (congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _)
  have hz1 : Γ ⊢[PRAAx]
      dvd (pw p zero) (zabs (im (ComplexLogarithmRemainder.oneCode : PTm n))) :=
    (congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _)
  exact qDivisible_of_represents hp qone_canonical
    (le_refl one) hone hz0 hz1 (GaussianRationalHorner.ofGaussian_represents _ one (le_refl one))

theorem qDivisible_qadd {p k q r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) (hr : Γ ⊢[PRAAx] qDivisible p k r) :
    Γ ⊢[PRAAx] qDivisible p k (qadd q r) :=
  .andI
    (sDivisible_congr p k (fst_pair _ _).eqSymm (sDivisible_add hp hq.andE₁ hr.andE₁))
    (sDivisible_congr p k (snd_pair _ _).eqSymm (sDivisible_add hp hq.andE₂ hr.andE₂))

theorem qDivisible_qnegative {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p k (qnegative q) :=
  .andI
    (sDivisible_congr p k (fst_pair _ _).eqSymm (sDivisible_negative hp hq.andE₁))
    (sDivisible_congr p k (snd_pair _ _).eqSymm (sDivisible_negative hp hq.andE₂))

theorem qDivisible_qsub {p k q r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) (hr : Γ ⊢[PRAAx] qDivisible p k r) :
    Γ ⊢[PRAAx] qDivisible p k (qsub q r) :=
  qDivisible_qadd hp hq (qDivisible_qnegative hp hr)

theorem qDivisible_qmul {p j k q r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p j q) (hr : Γ ⊢[PRAAx] qDivisible p k r) :
    Γ ⊢[PRAAx] qDivisible p (j + k) (qmul q r) :=
  .andI
    (sDivisible_congr p (j + k) (fst_pair _ _).eqSymm
      (sDivisible_add hp (sDivisible_multiply hp hq.andE₁ hr.andE₁)
        (sDivisible_negative hp (sDivisible_multiply hp hq.andE₂ hr.andE₂))))
    (sDivisible_congr p (j + k) (snd_pair _ _).eqSymm
      (sDivisible_add hp (sDivisible_multiply hp hq.andE₁ hr.andE₂)
        (sDivisible_multiply hp hq.andE₂ hr.andE₁)))

theorem qDivisible_point {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p k (point q) :=
  qDivisible_qadd hp (qDivisible_qzero p k hp)
    (.andI (sDivisible_congr p k (fst_pair _ _).eqSymm hq.andE₁)
      (sDivisible_congr p k (snd_pair _ _).eqSymm (sDivisible_negative hp hq.andE₂)))

theorem qDivisible_recode {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p k (recode q) :=
  qDivisible_qadd hp (qDivisible_qzero p k hp) hq

theorem qIntegral_point {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qIntegral p q) : Γ ⊢[PRAAx] qIntegral p (point q) :=
  qDivisible_point hp hq

theorem qIntegral_recode {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qIntegral p q) : Γ ⊢[PRAAx] qIntegral p (recode q) :=
  qDivisible_recode hp hq

private def powDivLaw (p u c k : PTm n) : Fm PTm n :=
  qDivisible p (u * k) (power c k)

ipra_subst powDivLaw [subst_qDivisible, subst_power]

theorem qDivisible_power {p u c : PTm n} (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] qDivisible p u c) :
    Γ ⊢[PRAAx] qDivisible p (u * k) (power c k) := by
  have hp_sh : Γ.map Fm.shift ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Fm.shift, subst_prime, Syn.shift] using hp.shift
  have hc_sh : Γ.map Fm.shift ⊢[PRAAx] qDivisible (Syn.shift p) (Syn.shift u) (Syn.shift c) := by
    simpa only [Fm.shift, subst_qDivisible, Syn.shift] using hc.shift
  have all : Γ ⊢[PRAAx]
      .all (powDivLaw (Syn.shift p) (Syn.shift u) (Syn.shift c) (var 0)) := by
    ipra_qfind (qDivisible_QF _ _ _) [subst_powDivLaw]
    · exact qDivisible_congr_exp p (power c zero) (mul_zero u).eqSymm
        (qDivisible_congr p zero (power_zero c).eqSymm (qIntegral_qone p hp))
    · have ih : (powDivLaw (Syn.shift p) (Syn.shift u) (Syn.shift c) (var 0) ::
          Γ.map Fm.shift) ⊢[PRAAx]
          qDivisible (Syn.shift p) (Syn.shift u * succ (var 0))
            (qmul (power (Syn.shift c) (var 0)) (Syn.shift c)) :=
        qDivisible_congr_exp (Syn.shift p) _ (mul_succ (Syn.shift u) (var 0)).eqSymm
          (qDivisible_qmul hp_sh.wk Prf.hyp0 hc_sh.wk)
      exact qDivisible_congr (Syn.shift p) _ (power_succ (Syn.shift c) (var 0)).eqSymm ih
  have hk : Γ ⊢[PRAAx] powDivLaw p u c k := by
    ipra_simpa_inst [subst_powDivLaw] using all.allE k
  exact hk

def qDivisibleTerms (p k : PTm n) (t : PTm 2) (T x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    qDivisible (Syn.shift p) (Syn.shift k) (inst2 t (var 0) (Syn.shift x)))

ipra_subst qDivisibleTerms [subst_qDivisible, subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem qDivisible_term {p k : PTm n} (t : PTm 2) {T x i : PTm n}
    (h : Γ ⊢[PRAAx] qDivisibleTerms p k t T x) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] qDivisible p k (inst2 t i x) := by
  have e : Γ ⊢[PRAAx] lt i T ⟶ qDivisible p k (inst2 t i x) := by
    simpa only [qDivisibleTerms, Fm.subst_imp, subst_lt, subst_qDivisible, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact .impE e hi

private def sumDivLaw (p k : PTm n) (t : PTm 2) (T x j : PTm n) : Fm PTm n :=
  le j T ⟶ qDivisible p k (GaussianRationalFiniteSum.sum t j x)

ipra_subst sumDivLaw [subst_le, subst_qDivisible, subst_sum]

private theorem sumDivLaw_QF (p k : PTm n) (t : PTm 2) (T x j : PTm n) :
    (sumDivLaw p k t T x j).QF :=
  ⟨le_QF _ _, qDivisible_QF _ _ _⟩

theorem qDivisible_sum {p k : PTm n} (t : PTm 2) (T x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] qDivisibleTerms p k t T x) :
    Γ ⊢[PRAAx] qDivisible p k (GaussianRationalFiniteSum.sum t T x) := by
  have hp_sh : Γ.map Fm.shift ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Fm.shift, subst_prime, Syn.shift] using hp.shift
  have h_sh : Γ.map Fm.shift ⊢[PRAAx]
      qDivisibleTerms (Syn.shift p) (Syn.shift k) t (Syn.shift T) (Syn.shift x) := by
    simpa only [Fm.shift, subst_qDivisibleTerms, Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx]
      .all (sumDivLaw (Syn.shift p) (Syn.shift k) t (Syn.shift T) (Syn.shift x) (var 0)) := by
    ipra_qfind (sumDivLaw_QF _ _ _ _ _ _) [subst_sumDivLaw]
    · exact .impI (qDivisible_congr p k (GaussianRationalFiniteSum.sum_zero t x).eqSymm
        (qDivisible_qzero p k hp).wk)
    · refine .impI (qDivisible_congr (Syn.shift p) (Syn.shift k)
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm ?_)
      refine qDivisible_qadd hp_sh.wk.wk
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0)) ?_
      exact qDivisible_term t h_sh.wk.wk Prf.hyp0
  have last : Γ ⊢[PRAAx] sumDivLaw p k t T x T := by
    simpa only [subst_sumDivLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE T
  exact .impE last (le_refl T)

/-! ## Variable-Rank Matrix `p`-Divisibility and Reflection Bit -/

def matDivisibleRow (p k A N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    qDivisible (Syn.shift p) (Syn.shift k) (cell (Syn.shift A) (Syn.shift i) (var 0)))

def matDivisible (p k A M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    matDivisibleRow (Syn.shift p) (Syn.shift k) (Syn.shift A) (Syn.shift N) (var 0))

def matIntegral (p A M N : PTm n) : Fm PTm n := matDivisible p zero A M N

ipra_subst matDivisibleRow [Syn.subst_shift, Syn.shift_subst, subst_qDivisible, subst_cell]
ipra_subst matDivisible [Syn.subst_shift, Syn.shift_subst, subst_matDivisibleRow]
ipra_subst matIntegral [subst_matDivisible, PTm.subst_zero]

private def sDivisibleB {m : ℕ} (p k x : PTm m) : BFm m :=
  .and (.not (.eq (rem (denominatorOf x) p) zero))
    (.eq (rem (zabs (numeratorOf x)) (pw p k)) zero)

private def qDivisibleB {m : ℕ} (p k q : PTm m) : BFm m :=
  .and (sDivisibleB p k (fstT q)) (sDivisibleB p k (sndT q))

def matDivisibleSyntax (p k A M N : PTm n) : BFm n :=
  .all M (.all (Syn.shift N)
    (qDivisibleB (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift k))
      (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))))

def matDivisibleBit (p k A M N : PTm n) : PTm n :=
  bit (matDivisibleSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![p, k, A, M, N]

@[simp] theorem subst_matDivisibleBit {l : ℕ} (σ : Fin n → PTm l) (p k A M N : PTm n) :
    Syn.subst σ (matDivisibleBit p k A M N) =
      matDivisibleBit (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ A)
        (Syn.subst σ M) (Syn.subst σ N) := by
  simpa only [matDivisibleBit, bit_subst] using by
    congr 1; ext i; fin_cases i <;> rfl

private theorem matDivisible_bit_iff (p k A M N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (matDivisibleBit p k A M N ≐ one) (matDivisible p k A M N) := by
  have r := bounded_reflection (Γ := Γ)
    (matDivisibleSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![p, k, A, M, N]
  simpa only [matDivisibleBit, matDivisibleSyntax, qDivisibleB, sDivisibleB, formula,
    matDivisible, matDivisibleRow, qDivisible, sDivisible, integral, dvd, rem,
    Fm.subst_all, Fm.subst_imp, Fm.subst_and, subst_neg, Fm.subst_eq, subst_lt, subst_ap2,
    subst_fstT, subst_sndT, subst_denominatorOf, Foundations.GapDecision.subst_zabs,
    subst_numeratorOf, subst_cell, Syn.subst_var, PTm.subst_zero, Syn.up_zero, Syn.up_succ,
    Syn.up_one, Syn.shift_var, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using r

theorem matDivisible_of_bit {p k A M N : PTm n}
    (h : Γ ⊢[PRAAx] matDivisibleBit p k A M N ≐ one) :
    Γ ⊢[PRAAx] matDivisible p k A M N :=
  (matDivisible_bit_iff p k A M N).iffMp h

theorem bit_of_matDivisible {p k A M N : PTm n}
    (h : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisibleBit p k A M N ≐ one :=
  (matDivisible_bit_iff p k A M N).iffMpr h

theorem matDivisible_at {p k A M N i j : PTm n}
    (h : Γ ⊢[PRAAx] matDivisible p k A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qDivisible p k (cell A i j) := by
  have r : Γ ⊢[PRAAx] matDivisibleRow p k A N i := by
    ipra_elim h at i with [hi] using [matDivisible, subst_matDivisibleRow]
  ipra_elim r at j with [hj] using [matDivisibleRow, subst_qDivisible, subst_cell]

theorem matDivisible_congr_exp {p j k A M N : PTm n} (hk : Γ ⊢[PRAAx] j ≐ k)
    (h : Γ ⊢[PRAAx] matDivisible p j A M N) : Γ ⊢[PRAAx] matDivisible p k A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hk, h] using [subst_matDivisible]
  exact qDivisible_congr_exp _ _ hk (matDivisible_at h hi hj)

theorem matDivisible_congr_prime {p p' k A M N : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (h : Γ ⊢[PRAAx] matDivisible p k A M N) : Γ ⊢[PRAAx] matDivisible p' k A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, h] using [subst_matDivisible]
  exact qDivisible_congr_prime _ _ hp (matDivisible_at h hi hj)

theorem matDivisible_of_same {p k A B M N : PTm n}
    (hs : Γ ⊢[PRAAx] same A B M N) (h : Γ ⊢[PRAAx] matDivisible p k B M N) :
    Γ ⊢[PRAAx] matDivisible p k A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hs, h] using [subst_same, subst_matDivisible]
  exact qDivisible_congr _ _ (read hs hi hj).eqSymm (matDivisible_at h hi hj)

theorem matDivisible_mono {p j k A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hjk : Γ ⊢[PRAAx] le j k) (h : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisible p j A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, hjk, h] using [subst_prime, subst_le, subst_matDivisible]
  exact qDivisible_mono hp hjk (matDivisible_at h hi hj)

theorem matIntegral_of_divisible {p k A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matIntegral p A M N :=
  matDivisible_mono hp (zero_le k) h

theorem matDivisible_matAdd {p k A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p k A M N) (hb : Γ ⊢[PRAAx] matDivisible p k B M N) :
    Γ ⊢[PRAAx] matDivisible p k (matAdd A B M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha, hb] using [subst_prime, subst_matDivisible, subst_matAdd]
  exact qDivisible_congr _ _ (matAdd_at _ _ _ _ _ _ hi hj).eqSymm
    (qDivisible_qadd hp (matDivisible_at ha hi hj) (matDivisible_at hb hi hj))

theorem matDivisible_matSub {p k A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p k A M N) (hb : Γ ⊢[PRAAx] matDivisible p k B M N) :
    Γ ⊢[PRAAx] matDivisible p k (matSub A B M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha, hb] using [subst_prime, subst_matDivisible, subst_matSub]
  exact qDivisible_congr _ _ (matSub_at _ _ _ _ _ _ hi hj).eqSymm
    (qDivisible_qsub hp (matDivisible_at ha hi hj) (matDivisible_at hb hi hj))

theorem matDivisible_matScale {p j k c A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] qDivisible p j c) (ha : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisible p (j + k) (matScale c A M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, hc, ha]
    using [subst_prime, subst_qDivisible, subst_matDivisible, subst_matScale]
  exact qDivisible_congr _ _ (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (qDivisible_qmul hp hc (matDivisible_at ha hi hj))

theorem matIntegral_matId (p N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matIntegral p (matId N) N N := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp] using [subst_prime, subst_matId]
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · have e := (matId_at (Syn.shift (Syn.shift N)) (var 1) (var 0) hi.wk hj.wk).eqTrans
      (delta_equal _ _ Prf.hyp0)
    exact qDivisible_congr _ zero e.eqSymm (qIntegral_qone _ hp.wk)
  · have e := (matId_at (Syn.shift (Syn.shift N)) (var 1) (var 0) hi.wk hj.wk).eqTrans
      (delta_unequal _ _ Prf.hyp0)
    exact qDivisible_congr _ zero e.eqSymm (qDivisible_qzero _ zero hp.wk)

theorem matDivisible_adjoint {p k A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisible p k (adjoint A M N) N M := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha] using [subst_prime, subst_matDivisible, subst_adjoint]
  exact qDivisible_congr _ _ (adjoint_at _ _ _ _ _ hj hi).eqSymm
    (qDivisible_point hp (matDivisible_at ha hj hi))

theorem matDivisible_rightMap {p j k A B M K N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p j A M K)
    (hb : Γ ⊢[PRAAx] matDivisible p k B K N) :
    Γ ⊢[PRAAx] matDivisible p (j + k) (rightMap A B M K N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha, hb] using [subst_prime, subst_matDivisible, subst_rightMap]
  refine qDivisible_congr _ _ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_
  refine qDivisible_sum _ _ _ hp ?_
  unfold qDivisibleTerms
  ipra_enter [ht] with [hp, ha, hb, hi, hj]
    using [subst_prime, subst_matDivisible, subst_scalarData, subst_cell]
  exact qDivisible_congr _ _ (scalar_body_at _ _ _ _ _).eqSymm
    (qDivisible_qmul hp (matDivisible_at ha hi ht) (matDivisible_at hb ht hj))

theorem matIntegral_rightMap {p A B M K N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matIntegral p A M K) (hb : Γ ⊢[PRAAx] matIntegral p B K N) :
    Γ ⊢[PRAAx] matIntegral p (rightMap A B M K N) M N :=
  matDivisible_congr_exp (add_zero zero) (matDivisible_rightMap hp ha hb)

theorem matDivisible_pull {p k G' F N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hG' : Γ ⊢[PRAAx] matIntegral p G' N N) (hF : Γ ⊢[PRAAx] matDivisible p k F N N) :
    Γ ⊢[PRAAx] matDivisible p (k + k) (pull G' F N) N N := by
  have h1 := matDivisible_congr_exp (zero_add k) (matDivisible_rightMap hp hG' hF)
  exact matDivisible_rightMap hp (matDivisible_adjoint hp hF) h1

theorem matIntegral_pull {p G' F N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hG' : Γ ⊢[PRAAx] matIntegral p G' N N) (hF : Γ ⊢[PRAAx] matIntegral p F N N) :
    Γ ⊢[PRAAx] matIntegral p (pull G' F N) N N :=
  matDivisible_congr_exp (add_zero zero) (matDivisible_pull hp hG' hF)

#print axioms qDivisible_power
#print axioms qDivisible_sum
#print axioms matDivisible_of_bit
#print axioms bit_of_matDivisible
#print axioms matDivisible_rightMap
#print axioms matDivisible_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedPAdicIntegrality
