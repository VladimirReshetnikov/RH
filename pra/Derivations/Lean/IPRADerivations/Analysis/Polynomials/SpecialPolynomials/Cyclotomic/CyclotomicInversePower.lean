import IPRADerivations.Algebra.QuadraticMatrixProduct
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarComposition
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisInput
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceShift

/-! # Inverse powers in the cyclotomic quotient

Column k stores the reduced coefficients of Z^(P−k). Since Φ_P divides
Z^P−1, this also works for k = 0, where the stored exponent is P.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.QBody (terms termArgs terms_at product)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow)
open CyclotomicTraceDerivative (basis period_divides)
open GaussianMonicCyclicBasis (unitRows)
open GaussianMonicShiftedOrbit (orbit_table_cell)
open GaussianMonicTrace (atPower subst_atPower orbitOperator subst_orbitOperator
  operator_cell operator_shift shift_twice period_action)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (values_lookup)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement stage)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianRationalHorner (qmul canonical_congr horner_canonical)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open GaussianSignedAction (code)
open GaussianSignedScalar (signed_balance signed_congr signed_mul signed_sum)
open RationalGaussianEmbedding (embed embed_one scalarZero scalarOne subst_scalarOne)
open RationalMonicAction (action constant_action)
open RationalMonicConstant (constant subst_constant shape)
open RationalSquareComposition (same subst_same compose refl get)
open SpreadNeighborTraceReduction (modulus powers subst_powers at_slot identity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inversePowers : QBody :=
  QBody.bundle (k := 1) ⟨coefficient (var 2) (var 1) (monus (var 2) (var 0)),ZT.ofNat zero⟩

theorem inverse_powers_at (P h k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (inversePowers.cell h k P)
      ⟨coefficient P h (monus P k),ZT.ofNat zero⟩ := by
  have e := QBody.bundle_at (Γ := Γ) (k := 1)
    ⟨coefficient (var 2) (var 1) (monus (var 2) (var 0)),ZT.ofNat zero⟩ k ![h,P]
  simp only [subst_coefficient,PTm.subst_monus,ZT.subst_ofNat,PTm.subst_zero] at e
  exact e

private theorem operator_entry (P h t j : PTm n) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] cell (orbitOperator (cyclotomicRow P) (phi P) t) h j ≐
      entry (powers P (t+j)) (slot (phi P) h) := by
  let m := phi P
  refine (operator_cell _ _ _ _ _ hh hj).eqTrans
    ((orbit_table_cell (modulus P) m zero (embed scalarZero) m t _ _
      (slot_range m h hh) (slot_range m j hj)).eqTrans ?_)
  ipra_rw [slot_complement m j hj] using [subst_entry,GaussianMonicCyclicBasis.subst_orbit]

private theorem unit_action (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (action F (constant scalarOne m) m) (diagonal qone m m) m := by
  have e := constant_action F (constant scalarOne m) m scalarOne hm (.eqRefl _)
  ipra_rw [embed_one] at e using [subst_same,subst_diagonal]
  exact e

private def raised (P t : PTm n) :=
  atPower (cyclotomicRow P) (constant scalarOne (phi P)) (phi P) t

private theorem raised_first (P h t : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] cell (raised P t) h zero ≐ code (coefficient P h t) := by
  let F := cyclotomicRow P
  let m := phi P
  let A := orbitOperator F m t
  have hb := basis P hp
  have hm : Γ ⊢[PRAAx] lt zero m := hb.andE₁
  have e := operator_entry P h t zero hh hm
  ipra_rw [add_zero t] at e using [subst_entry,subst_powers]
  have c := canonical_congr e (canonical_congr
    (values_lookup (stage (modulus P) (unitRows m) m zero zero t)
      m (embed scalarZero) _ (slot_range m h hh)) (horner_canonical _ _ _))
  exact ipra_chain Prf.eqTrans [
    (operator_shift F (constant scalarOne m) m t h zero hm hb.andE₂.andE₂
      (shape scalarOne m) hh hm).eqSymm,
    get (compose (refl A m) (unit_action F m hm)) hh hm,
    RationalScalarComposition.right A qone m h zero hh hm,
    qmul_commutative qone (cell A h zero), qmul_one_right _ c,
    e, coefficient_code P h t hp hh]

theorem inverse_power (P h k : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] ZT.eq (coefficient P h (monus P k+k)) (ZT.ofNat (eqb h zero)) := by
  let F := cyclotomicRow P
  let m := phi P
  have hb := basis P hp
  have hm : Γ ⊢[PRAAx] lt zero m := hb.andE₁
  have kp := le_of_lt (lt_of_lt_of_le hk (phi_le_self P))
  have e : Γ ⊢[PRAAx] monus P k+k ≐ succ (pred P) :=
    (add_comm _ _).eqTrans ((eq_add_of_le kp).eqSymm.eqTrans (Common.pos_of_one_le hp))
  have d := period_divides (Γ := Γ) (pred P)
  ipra_rw [← Common.pos_of_one_le hp] at d using
    [GaussianPowerFactorMonicQuotient.subst_zeroRemainder,CyclotomicRowsConstantBridge.subst_monicList,
      subst_cyclotomicRow,phi,subst_ap2]
  have p := period_action F (constant scalarOne m) m (pred P) hm hb.andE₂.andE₂
    (shape scalarOne m) d
  ipra_rw [← e] at p using [subst_same,subst_atPower]
  refine ZT.eq_trans ?_ (coefficient_delta P h zero hp hh hm)
  apply signed_balance
  exact ipra_chain Prf.eqTrans [
    (raised_first P h _ hp hh).eqSymm,
    get p hh hm, get (unit_action F m hm) hh hm,
    RationalScalarComposition.entry qone m h zero hh hm, qmul_one_right _ (delta_canonical h zero),
    (identity hp hh hm).eqSymm, at_slot hh hp, coefficient_code P h zero hp hh]

private theorem inverse_term (a b : ZT n) (P h k l j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    let T := (terms powerMatrix inversePowers).val j (termArgs a b h k (pairT l P) P)
    Γ ⊢[PRAAx] qmul (cell (orbitOperator (cyclotomicRow P) (phi P) l) h j)
      (cell (raised P (monus P k)) j zero) ≐ code T.re ⋏ ZT.eq T.im (ZT.ofNat zero) := by
  intro T
  have e := terms_at (Γ := Γ) powerMatrix inversePowers a b h k (pairT l P) P j
  have u := power_matrix_at (Γ := Γ) P l h j
  have v := inverse_powers_at (Γ := Γ) P j k
  have t : Γ ⊢[PRAAx] QT.eqFm T
      ⟨coefficient P h (l+j) * coefficient P j (monus P k),ZT.ofNat zero⟩ := by
    refine .andI (ZT.eq_trans e.andE₁ ?_) (ZT.eq_trans e.andE₂ ?_)
    · ipra_zlc [QT.mul] ZT.toZ Γ (inversePowers.cell j k P).re * u.andE₁ +
        ZT.toZ Γ (coefficient P h (l+j)) * v.andE₁ + ZT.toZ Γ (a*(inversePowers.cell j k P).im) * u.andE₂
    · ipra_zlc [QT.mul]
        ZT.toZ Γ ((inversePowers.cell j k P).re+b*(inversePowers.cell j k P).im) * u.andE₂ +
        ZT.toZ Γ (powerMatrix.cell h j (pairT l P)).re * v.andE₂
  have x := (operator_entry P h l j hh hj).eqTrans (coefficient_code P h (l+j) hp hh)
  have y := raised_first P j (monus P k) hp hj
  exact .andI ((qmul_congr x y).eqTrans
    ((signed_mul _ _ _ _).eqTrans (signed_congr (ZT.eq_symm t.andE₁)))) t.andE₂

/-- Multiplication by a power on any inverse column, before imposing a diagonal condition. -/
theorem inverse_shift (a b : ZT n) (P h k l : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (product powerMatrix inversePowers a b (phi P) h k (pairT l P) P)
      ⟨coefficient P h (monus P k+l),ZT.ofNat zero⟩ := by
  let F := cyclotomicRow P
  let m := phi P
  let X := orbitOperator F m l
  let Y := raised P (monus P k)
  let T := terms powerMatrix inversePowers
  let r := termArgs a b h k (pairT l P) P
  have hb := basis P hp
  have hm : Γ ⊢[PRAAx] lt zero m := hb.andE₁
  have d := shift_twice F (constant scalarOne m) m (monus P k) l hm hb.andE₂.andE₂
    (shape scalarOne m)
  have c : Γ ⊢[PRAAx] cell (RationalSquareComposition.mul X Y m) h zero ≐ code (T.re.sum m r) := by
    refine (right_map_cell X Y m m m h zero hh hm).eqTrans
      (signed_sum scalarBody T.re.pos T.re.neg m (scalarData X Y h zero) r ?_)
    ipra_enter [hj] with [hp,hh] using [subst_scalarData,X,Y,F,m,raised,subst_orbitOperator,
      subst_atPower,subst_constant,subst_scalarOne,subst_cyclotomicRow,phi,subst_ap2,
      r,termArgs,subst_args,subst_pairT]
    ipra_scope j sh Δ
    exact (scalar_body_at _ _ _ _ _).eqTrans
      (inverse_term (liftZ a) (liftZ b) (sh P) (sh h) (sh k) (sh l) j hp hh hj).andE₁
  refine .andI ?_ (ZT.derive ?_)
  · exact signed_balance (c.eqSymm.eqTrans ((get d hh hm).eqTrans (raised_first P h _ hp hh)))
  · refine (ZB.toZ_sum_zero_of_all T.im m r ?_).trans (by simp)
    ipra_enter [hj] with [hp,hh] using [m,phi,subst_ap2,r,termArgs,subst_args,subst_pairT]
    ipra_scope j sh Δ
    exact (inverse_term (liftZ a) (liftZ b) (sh P) (sh h) (sh k) (sh l) j hp hh hj).andE₂

/-- Applying Z^k to its inverse column gives the constant polynomial 1. -/
theorem inverse_product (a b : ZT n) (P h k : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (product powerMatrix inversePowers a b (phi P) h k (pairT k P) P)
      ⟨ZT.ofNat (eqb h zero),ZT.ofNat zero⟩ := by
  have d := inverse_shift a b P h k k hp hh
  exact .andI (ZT.eq_trans d.andE₁ (inverse_power P h k hp hh hk)) d.andE₂

#print axioms inverse_powers_at
#print axioms inverse_power
#print axioms inverse_shift
#print axioms inverse_product

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
