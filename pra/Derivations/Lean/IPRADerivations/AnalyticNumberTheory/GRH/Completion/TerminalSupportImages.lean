import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportBudget

/-! The packet stores the image of a cleared coefficient. A bound
on that raw entry scales by its own positive denominator, which
is read from the live source and cancels before summation. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportImages

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexLogarithmRemainder (oneCode normSq_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalL1 (raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_to_cleared bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE)
open TerminalGeneratorCoordinate (selectedRows)
open TerminalGeneratorMixed (factor image)
open TerminalGeneratorProjection (target)
open TerminalGeneratorTranslate (entries)
open TerminalRateCeiling (under)
open TerminalRateMargin (cap)
open TerminalRestrictedMass (size)
open TerminalSupportEnvelope (envelope heights)
open TerminalThetaPolynomial (support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raw (P i A B : PTm n) := bounded (entry (sndT P) i) (fstT P*A) B

def bounds (a : PTm 2) (U i X y B : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  raw (cell (support (Syn.shift U)) (var 0) zero) (Syn.shift i)
    (inst2 a (var 0) (Syn.shift y)) (Syn.shift B))

ipra_subst raw
ipra_subst bounds [Syn.subst_shift,Syn.shift_subst]

theorem cancel (P m i A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hd : Γ ⊢[PRAAx] le one (fstT P)) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] raw P i A B) :
    Γ ⊢[PRAAx] bounded (target P m i) A B := by
  let d := fstT P
  have hf : Γ ⊢[PRAAx] bounded (factor d) one d := by
    refine bounded_of_cleared _ _ _ _ _ hd hd (ofGaussian_represents oneCode d hd) ?_
    exact le_congr (congrMul (.eqRefl _) normSq_one.eqSymm) (by ipra_ring) (le_refl (d*d*one))
  have step := bounded_product _ _ _ _ _ _ hd hb hf h
  have scaled := bound_congr (image P m i hi).eqSymm (one_mul _) (.eqRefl _) step
  have unit := raw_den_positive (Γ := Γ) (target P m i)
  have rep := raw_represents (Γ := Γ) (target P m i)
  have x := bounded_to_cleared _ _ _ _ _ unit (positive_product hd hb) rep scaled
  refine bounded_of_cleared _ _ _ _ _ unit hb rep ?_
  apply RationalValueBounds.positive_cancel (positive_product hd hd)
  exact le_congr (by ipra_ring) (by ipra_ring) x

theorem live (a : PTm 2) (F U m D H j G X i y B : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hG : Γ ⊢[PRAAx] le one G)
    (hb : Γ ⊢[PRAAx] le one B)
    (src : Γ ⊢[PRAAx] selectedRows F U m D H j G X)
    (h : Γ ⊢[PRAAx] bounds a U i X y B) :
    Γ ⊢[PRAAx] envelope a U m i X y B := by
  ipra_specialize src at zero as t with [hG] using [selectedRows]
  have row := t.andE₁
  unfold envelope
  ipra_enter [hx] with [hi,hb,h,row]
  ipra_specialize row at (var 0) as s with [hx] using [entries]
  ipra_specialize h at (var 0) as v with [hx] using [bounds]
  exact cancel _ _ _ _ _ hi s.andE₂.andE₁ hb v

theorem cover (a : PTm 2) (F U m D H j G X i y B A E J Y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hG : Γ ⊢[PRAAx] le one G)
    (hb : Γ ⊢[PRAAx] le one B) (hJ : Γ ⊢[PRAAx] le one J)
    (src : Γ ⊢[PRAAx] selectedRows F U m D H j G X)
    (h : Γ ⊢[PRAAx] bounds a U i X y B)
    (hA : Γ ⊢[PRAAx] le E A) (total : Γ ⊢[PRAAx] le (heights a X y*E) (A*B))
    (log : Γ ⊢[PRAAx] under A E J (ZT.ofNat (J*Y))) :
    Γ ⊢[PRAAx] rationalLE (size U m i X) (cap J (ZT.ofNat (J*succ (succ Y)))) :=
  TerminalSupportBudget.cover a _ _ _ _ _ _ (binaryLength X) _ _ _ _ hJ hb
    (binary_length_correct _).andE₁ (live a _ _ _ _ _ _ _ _ _ _ _ hi hG hb src h) hA total log

#print axioms cancel
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportImages
