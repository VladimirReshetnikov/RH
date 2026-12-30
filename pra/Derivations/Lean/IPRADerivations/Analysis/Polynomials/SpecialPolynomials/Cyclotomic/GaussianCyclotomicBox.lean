import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianCyclotomicRecovery
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedLinearForm
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianQuadraticSeparation

/-! # Recovering a large coordinate from approximate linear forms

For each primitive phase suppose one linear form on a vector recovers
the polynomial value to absolute error at most two. The weights have
bounded total radius. A single large coefficient then precludes a box
around the origin, even when the measurement clocks differ by phase. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCyclotomicBox

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCyclotomicRecovery (amplification coefficient_bound)
open GaussianNamedEnergy (inside subst_inside)
open GaussianNamedFiniteProductFamily (regularRows radius subst_regularRows subst_radius)
open GaussianNamedLinearForm (nameF data subst_data nearby)
open GaussianRationalHorner (evaluate subst_evaluate qmul qadd)
open GaussianSignedPoint (signedPoint)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalMetric (bounded qnegative distanceBounded subst_distanceBounded subst_bounded)
open TerminalVacuumCyclotomicPairSeparation (clock)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes)
open TerminalVacuumCyclotomicVandermondeEval (valuesBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (f g : PR 2) (t u : PTm 2) (N x y H z k : PTm n) : Fm PTm n :=
  regularRows g u N y ⋏ le (radius g u N y) H ⋏
    distanceBounded z (ap2 (nameF f g t u) k (data N x y)) two one

def observations (f g : PR 2) (t u w k : PTm 2) (N x y H C L m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ observation f g t u (Syn.shift N) (Syn.shift x)
    (inst2 w (var 0) (Syn.shift y)) (Syn.shift H)
    (evaluate (Syn.shift C) (entry (Syn.shift L) (var 0))) (inst2 k (var 0) (Syn.shift y)))

ipra_subst observation [subst_regularRows,subst_radius,subst_distanceBounded,subst_data]
ipra_subst observations [Syn.shift_subst,Syn.subst_shift,subst_observation,subst_evaluate,subst_entry]

theorem from_box (f g : PR 2) (t u w k : PTm 2) (N x y H C L m r B : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (two*(two*B)) r)
    (hf : Γ ⊢[PRAAx] regularRows f t N x)
    (obs : Γ ⊢[PRAAx] observations f g t u w k N x y H C L m)
    (box : Γ ⊢[PRAAx] inside f t N x zero r (two*B)) :
    Γ ⊢[PRAAx] valuesBounded C L m ((H+one)*r) B := by
  unfold valuesBounded
  ipra_enter [hj] with [hb,hr,hf,box] using [subst_regularRows,subst_inside,subst_bounded,subst_evaluate,subst_entry]
  have row := Prf.impE obs.allOpen.wk hj
  exact nearby f g t u _ _ _ _ _ _ _ _ hb hr hf row.andE₁ row.andE₂.andE₁ box row.andE₂.andE₂

/-- One polynomial coefficient of modulus at least r/A rules out simultaneous
smallness of the input coordinates. Only the indicated phase table is tested. -/
theorem outside (f g : PR 2) (t u w k : PTm 2) (N x y H C p P i r A B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (clock P) p)
    (hC : Γ ⊢[PRAAx] length C ≐ phi P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (ha : Γ ⊢[PRAAx] le one A) (pay : Γ ⊢[PRAAx] lt (amplification P * (H+one) * A) B)
    (hr : Γ ⊢[PRAAx] le (two*(two*B)) r) (hf : Γ ⊢[PRAAx] regularRows f t N x)
    (obs : Γ ⊢[PRAAx] observations f g t u w k N x y H C (nodes p P) (phi P))
    (low : Γ ⊢[PRAAx] lower (coefficient C (pred (phi P)) i) r A) :
    Γ ⊢[PRAAx] neg (inside f t N x zero r (two*B)) := by
  have hb := le_trans (Common.one_le_succ _) pay
  have pos := le_trans (Common.one_le_mul _ _ Common.one_le_two
    (Common.one_le_mul _ _ Common.one_le_two hb)) hr
  refine .impI ?_
  have values := from_box f g t u w k N x y H C (nodes p P) (phi P) r B hb.wk hr.wk hf.wk obs.wk Prf.hyp0
  have cap := coefficient_bound C p P _ B i hP.wk hp.wk hC.wk hi.wk hb.wk values
  have cmp := lower_upper_order _ _ _ _ _ ha.wk hb.wk low.wk cap
  have bad : _ ⊢[PRAAx] le B (amplification P * (H+one) * A) :=
    Common.mul_cancel_le pos.wk (le_congr (.eqRefl _) (by ipra_ring) cmp)
  exact lt_irrefl _ _ (lt_of_lt_of_le pay.wk bad)

/-- A maximal pair of signed integer coefficients supplies the large coefficient
even if the quadratic generator is only known up to a small square error. -/
theorem signed_outside (f g : PR 2) (t u w k : PTm 2) (N x y H C p P i r B W d M a b c e : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (clock P) p)
    (hC : Γ ⊢[PRAAx] length C ≐ phi P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (pay : Γ ⊢[PRAAx] lt (amplification P * (H+one) * (two*(one+M))) B)
    (hr : Γ ⊢[PRAAx] le (two*(two*B)) r) (hf : Γ ⊢[PRAAx] regularRows f t N x)
    (obs : Γ ⊢[PRAAx] observations f g t u w k N x y H C (nodes p P) (phi P))
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] bounded W M one)
    (square : Γ ⊢[PRAAx] distanceBounded (qmul W W) (qnegative (signedPoint d zero)) one two)
    (entryEq : Γ ⊢[PRAAx] coefficient C (pred (phi P)) i ≐ qadd (signedPoint a b) (qmul W (signedPoint c e)))
    (ha : Γ ⊢[PRAAx] le (Common.ad a b) r) (hc : Γ ⊢[PRAAx] le (Common.ad c e) r)
    (extreme : Γ ⊢[PRAAx] (Common.ad a b ≐ r) ⋎ (Common.ad c e ≐ r)) :
    Γ ⊢[PRAAx] neg (inside f t N x zero r (two*B)) := by
  have hb := le_trans (Common.one_le_succ _) pay
  have pos := le_trans (Common.one_le_two_mul (two*B) (Common.one_le_two_mul B hb)) hr
  have low := GaussianQuadraticSeparation.signed_lower W d M r a b c e hd pos hw square ha hc extreme
  exact outside f g t u w k N x y H C p P i r (two*(one+M)) B hP hp hC hi
    (Common.one_le_two_mul _ (le_add_right _ _)) pay hr hf obs
    (GaussianRationalLowerBounds.lower_congr entryEq.eqSymm (.eqRefl _) (.eqRefl _) low)

#print axioms from_box
#print axioms outside
#print axioms signed_outside

end LeanProofs.IPRA.Analysis.GaussianCyclotomicBox
