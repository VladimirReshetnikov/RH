import IPRADerivations.Algebra.DividedPowers.ReducedRowDescent
import IPRADerivations.Algebra.DividedPowers.ProjectedScalarAction
import IPRADerivations.Algebra.DividedPowers.ScalarActionPrefix
import IPRADerivations.Algebra.FiniteSeries.FrobeniusConstant
import IPRADerivations.Algebra.FiniteSeries.WeightedNilpotence
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPower
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales

/-! # The leading coefficient of multiplication by an inert prime is a scalar

In a packet of odd prime modulus `p` whose generator is nilpotent, suppose
the multiplication series of `p` vanishes below `p²`. Its coefficient `b` at
`p²` squares to one (`prime_leading_square`), so it is the scalar `c·1` with
`c` its constant coordinate (`square_root_scalar`), and `c² ≡ 1` modulo `p`
(`prime_leading_scalar`).

For a weighted packet `X^D = p·u` modulo `p^k`, the reduction modulo `p` has
relation zero and a nilpotent generator (`weighted_generator_nilpotent`). If
an extension with split coefficient maps carries a square root `α` of `−δ`
acting on the translated coordinate, with `x² + δ` rootless modulo `p`, then
the vanishing below `p²` holds over the extension
(`projected_prime_square_of_speed`) and descends to the weighted packet
(`reduced_vanish_descent_hom`). So the reduced multiplication series of the
weighted packet vanishes below `p²` and its coefficient there is `c·1`,
`c² ≡ 1` (`weighted_leading_scalar`). In the form used by the inert criterion
this is `weighted_curve_action`: a `projectedCurveAction` at the index
`inertDegree p` with scalar `c`, and `c` nonzero modulo `p`.

The scalar `c` is a term in `p`, `D` and the reduction of the curve
parameter; it does not contain the precision or the unit `u`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot weighted_root_lt weighted_root_low)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power par_of_rem_two
  odd_succ_of_rem odd_power_succ)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open ExponentialScales (inertDegree inert_square)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- The constant coordinate of the unit is one. -/
theorem unit_constant_entry (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] entry (coeffUnit q F R S) zero ≐ one :=
  (entry_congr (MonicCoefficients.unit_basis q F R S hq hF hR) (.eqRefl zero)).eqTrans
    ((basis_at q F zero zero hq hF).eqTrans (eqb_of_eq (.eqRefl zero)))

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- The constant coordinate of the scalar `c·1` is `c` modulo `q`. -/
theorem scalar_constant_entry (q F R S c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] entry (coeffScalar q F R S c) zero ≐ rem c q := by
  have u0 := unit_constant_entry q F R S hq hF hR
  unfold coeffScalar
  rw [CoordinateCoefficients.coordinate_scale]
  exact (GRH.HeckeColengthResidueSums.scalar_vector_at _ _ _ _ _ hF).eqTrans
    (congrAp2 remF ((congrMul (.eqRefl c) u0).eqTrans (Common.mul_one_right c)) (.eqRefl q))

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Vanishing below `i` of a multiplication series passes to the shorter series. -/
theorem scalar_vanish_prefix (q F R S N a m e i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (he : Γ ⊢[PRAAx] le e N)
    (van : Γ ⊢[PRAAx] jetVanish q F (succ N) (scalarAction q F R S N a m) i) :
    Γ ⊢[PRAAx] jetVanish q F (succ e) (scalarAction q F R S e a m) i := by
  let c : TableContext Γ := ⟨q,F,R,S,N,hq,hF,hR⟩
  have rows := scalar_action_prefix c a m e he
  dsimp only [c] at rows
  unfold jetVanish
  ipra_enter [hj,hlt] with [rows,van,he] using [Foundations.SequencePrefix.subst_sameThrough,
    subst_jetVanish,subst_entry,subst_coeffZero,subst_scalarAction]
  exact (same_through_at rows (Common.le_of_lt_succ hj)).eqSymm.eqTrans
    (jet_vanish_at _ _ _ _ _ _ van (Common.lt_succ_of_le (le_trans (Common.le_of_lt_succ hj) he)) hlt)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- The bound of a vanishing statement may be replaced by an equal one. -/
theorem jet_vanish_index [Coefficients] (q F N A i j : PTm n) (h : Γ ⊢[PRAAx] i ≐ j)
    (van : Γ ⊢[PRAAx] jetVanish q F N A i) : Γ ⊢[PRAAx] jetVanish q F N A j := by
  ipra_rw [h.eqSymm] using [subst_jetVanish]
  exact van

omit [PackedMonicCoefficients] in
/-- With a nilpotent generator and vanishing below `p²`: the coefficient at `p²` of the
multiplication series of `p` is the scalar of its constant coordinate, whose square is one. -/
theorem prime_leading_scalar (p D U A d m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hD : Γ ⊢[PRAAx] le two D) (hU : Γ ⊢[PRAAx] lt U (pw p D))
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) d)
    (nilY : Γ ⊢[PRAAx] coeffPower p D U zero (basis p D one) (pw p m) ≐ coeffZero p D)
    (van : Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D U zero d A p) (p * p)) :
    let c := entry (entry (scalarAction p D U zero (p * p) A p) (p * p)) zero
    Γ ⊢[PRAAx] rem (c * c) p ≐ one ⋏
      entry (scalarAction p D U zero d A p) (p * p) ≐ coeffScalar p D U zero c := by
  intro c
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hD1 := le_trans Common.one_le_two hD
  let b := entry (scalarAction p D U zero (p * p) A p) (p * p)
  have hpd : Γ ⊢[PRAAx] le (p * p) d :=
    le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p)) hd
  have van0 := scalar_vanish_prefix p D U zero d A p (p * p + p * p + p + p) (p * p) h2 hD1 hU hd van
  have sqb := prime_leading_square p (quo p two) D U A hp (odd_succ_of_rem p odd) hD1 hU van0
  let tP : TableContext Γ := ⟨p,D,U,zero,p * p,h2,hD1,hU⟩
  let tD : TableContext Γ := ⟨p,D,U,zero,d,h2,hD1,hU⟩
  have hx : Γ ⊢[PRAAx] coeffScale p D one b ≐ b :=
    scalar_action_entry_reduced tP A p (p * p) (Common.lt_succ_of_le (le_refl _))
  have hsq : Γ ⊢[PRAAx] coeffMul p D U zero b b ≐ coeffUnit p D U zero :=
    (one_product p D U zero b b pos).eqSymm.eqTrans
      ((monic_unit_action p D U zero _ h2 hD1 hU).eqSymm.eqTrans sqb)
  have hsc : Γ ⊢[PRAAx] b ≐ coeffScalar p D U zero c :=
    square_root_scalar p D U zero b m (quo (pw p m) two) hp hD hU hx nilY (odd_power_succ p m odd) hsq
  have hs : Γ ⊢[PRAAx] coeffScalar p D U zero (c * c) ≐ coeffUnit p D U zero :=
    (coeff_scalar_mul p D U zero c c h2 hD1 hU).eqSymm.eqTrans
      ((mul_pair_congr p D U zero hsc.eqSymm hsc.eqSymm).eqTrans hsq)
  have cc : Γ ⊢[PRAAx] rem (c * c) p ≐ one :=
    (scalar_constant_entry p D U zero (c * c) h2 hD1 hU).eqSymm.eqTrans
      ((entry_congr hs (.eqRefl zero)).eqTrans (unit_constant_entry p D U zero h2 hD1 hU))
  have rows := scalar_action_prefix tD A p (p * p) hpd
  dsimp only [tD] at rows
  exact .andI cc ((same_through_at rows (le_refl _)).eqTrans hsc)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- A number whose square is one modulo `p` is nonzero modulo `p`. -/
theorem nonzero_of_square_one (p c : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (cc : Γ ⊢[PRAAx] rem (c * c) p ≐ one) : Γ ⊢[PRAAx] neg (rem c p ≐ zero) := by
  refine .impI ?_
  have z : (rem c p ≐ zero) :: Γ ⊢[PRAAx] rem (c * c) p ≐ zero :=
    dvd_mul' (Common.pos_of_one_le hp.wk) c Prf.hyp0
  exact succ_ne_zero' _ (a := zero) (cc.wk.eqSymm.eqTrans z)

/-- In a weighted packet, from an action of a square root of `−δ` over an extension with split
coefficient maps: the reduced multiplication series of `p` vanishes below `p²` and its coefficient
there is a scalar whose square is one modulo `p`. -/
theorem weighted_leading_scalar (f g : PTm 2) (p k D S u J r s x y d a δ α G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p k) D (weightedRoot (pw p k) p u) S (pw p k) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p k) D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g (pw p k) J (pw p k) D y)
    (αfix : Γ ⊢[PRAAx] coeffMul (pw p k) J r s (coeffUnit (pw p k) J r s) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) J r s α α ≐
      coeffScale (pw p k) J (pred (pw p k)) (coeffScalar (pw p k) J r s δ))
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) J r s (succ d) α
        (translatedCoordinate p k J r s d (inst2 f a x)) ≐
      evalJet (pw p k) J r s d (succ d) (translatedCoordinate p k J r s d (inst2 f a x)) G) :
    let A := inst2 projectBody a (pairT p D)
    let c := entry (entry (scalarAction p D zero zero (p * p) A p) (p * p)) zero
    Γ ⊢[PRAAx] rem (c * c) p ≐ one ⋏
      (jetVanish p D (succ d) (scalarAction p D zero zero d A p) (p * p) ⋏
        entry (scalarAction p D zero zero d A p) (p * p) ≐ coeffScalar p D zero zero c) := by
  intro A c
  let q := pw p k
  let R := weightedRoot q p u
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have dvdq := base_divides_power p k h2 hk
  have hD1 := le_trans Common.one_le_two hD
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q p D u qpos hD1
  have hU0 : Γ ⊢[PRAAx] lt zero (pw p D) := pw_one_le pos D
  have homD : Γ ⊢[PRAAx] coeffHom projectBody q D R S p D zero zero (pairT p D) :=
    projection_hom p q D D R S zero h2 hq dvdq hD1 (le_refl D) hR (weighted_root_low q p D u pos qpos dvdq)
  have hV := residue_relation_lt q p J r pos
  have homJ := full_hom q p J r s zero hq h2 dvdq hJ hr
  have p2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ pos pos
  have hpd : Γ ⊢[PRAAx] le (p * p) d :=
    le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p)) hd
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans p2 hpd
  have size : Γ ⊢[PRAAx] le (p * p) (succ d) := le_trans hpd (le_succ_self d)
  have ext := projected_prime_square_of_speed p k J r s d (inst2 f a x) δ α G hp (par_of_rem_two p odd)
    big miss hk hd1 hdk hJ hr αfix sq real size
  have van := reduced_vanish_descent_hom f g p q D R S J r s zero zero _ zero x y d a (p * p)
    h2 hq dvdq hD1 hR hU0 hJ hr hV homD homJ hom ret scal ext
  have hm : Γ ⊢[PRAAx] le D (pw p D) := le_trans (le_of_lt (lt_pw_two_self D)) (pw_le_pw D h2)
  have nilY := weighted_generator_nilpotent p q D D S u zero zero (pw p D) h2 hq dvdq hD hD1 (le_refl D)
    hU0 homD hm
  have lead := prime_leading_scalar p D zero A d D hp odd hD hU0 hd nilY van
  exact .andI lead.andE₁ (.andI van lead.andE₂)

/-- The same in the form of the inert criterion: multiplication by `p` on the weighted packet is
a projected curve action at the index `inertDegree p` with the scalar `c`, nonzero modulo `p`. -/
theorem weighted_curve_action (f g : PTm 2) (p k D S u J r s x y d a δ α G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p k) D (weightedRoot (pw p k) p u) S (pw p k) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p k) D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g (pw p k) J (pw p k) D y)
    (αfix : Γ ⊢[PRAAx] coeffMul (pw p k) J r s (coeffUnit (pw p k) J r s) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) J r s α α ≐
      coeffScale (pw p k) J (pred (pw p k)) (coeffScalar (pw p k) J r s δ))
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) J r s (succ d) α
        (translatedCoordinate p k J r s d (inst2 f a x)) ≐
      evalJet (pw p k) J r s d (succ d) (translatedCoordinate p k J r s d (inst2 f a x)) G) :
    let q := pw p k
    let R := weightedRoot q p u
    let A := inst2 projectBody a (pairT p D)
    let c := entry (entry (scalarAction p D zero zero (p * p) A p) (p * p)) zero
    Γ ⊢[PRAAx] neg (rem c p ≐ zero) ⋏
      projectedCurveAction p k D (inertDegree p) D R S zero zero d a (coeffScalar q D R S p) c
        (scalarAction q D R S d a p) := by
  intro q R A c
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have dvdq := base_divides_power p k h2 hk
  have hD1 := le_trans Common.one_le_two hD
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q p D u qpos hD1
  have hU0 : Γ ⊢[PRAAx] lt zero (pw p D) := pw_one_le pos D
  have homD : Γ ⊢[PRAAx] coeffHom projectBody q D R S p D zero zero (pairT p D) :=
    projection_hom p q D D R S zero h2 hq dvdq hD1 (le_refl D) hR (weighted_root_low q p D u pos qpos dvdq)
  have p2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ pos pos
  have hpd : Γ ⊢[PRAAx] le (p * p) d :=
    le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p)) hd
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans p2 hpd
  have main := weighted_leading_scalar f g p k D S u J r s x y d a δ α G hp odd big miss hk hD hJ hr hd hdk
    hom ret scal αfix sq real
  have hI := inert_square p hp
  let c0 : TableContext Γ := ⟨q,D,R,S,d,hq,hD1,hR⟩
  let tD : TableContext Γ := ⟨p,D,zero,zero,d,h2,hD1,hU0⟩
  have eq := scalar_action_map c0 tD projectBody (pairT p D) a p homD
  dsimp only [c0,tD] at eq
  have van := jet_vanish_index p D (succ d) _ (p * p) (succ (inertDegree p)) hI.eqSymm main.andE₂.andE₁
  have lead : Γ ⊢[PRAAx] entry (scalarAction p D zero zero d A p) (succ (inertDegree p)) ≐
      coeffScalar p D zero zero c :=
    (entry_congr (.eqRefl _) hI).eqTrans main.andE₂.andE₂
  have rows := Prf.andI van lead
  ipra_rw [← eq] at rows using [subst_jetVanish,subst_entry]
  exact .andI (nonzero_of_square_one p c pos main.andE₁)
    (.andI (translated_scalar_action p k D R S d a p hp hq hD1 hR hd1 pos) (.impI rows.wk))

#print axioms unit_constant_entry
#print axioms scalar_constant_entry
#print axioms scalar_vanish_prefix
#print axioms jet_vanish_index
#print axioms prime_leading_scalar
#print axioms nonzero_of_square_one
#print axioms weighted_leading_scalar
#print axioms weighted_curve_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
