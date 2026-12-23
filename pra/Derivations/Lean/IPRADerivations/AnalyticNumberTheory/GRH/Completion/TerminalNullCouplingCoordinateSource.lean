import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalExpansion
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Read a single coordinate after multiplying the local source

Choose one coordinate and one multiplier for the entire degree.
The untwisted coefficients can lie in the full monic algebra.
Only their projected values enter the rational congruences. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (degreeWord volume)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArithmetic (multiply)

variable {M : PRAModel} {x : M.V} {Γ : List (Fm PTm 1)}

private theorem monic_left {n : ℕ} {Δ : List (Fm PTm n)} (q F R S A : PTm n) {B C : PTm n}
    (e : Δ ⊢[PRAAx] B ≐ C) :
    Δ ⊢[PRAAx] monicMul q F R S A B ≐ monicMul q F R S A C :=
  product_congr _ _ _ (.eqRefl A) e

namespace SourcePlan

variable (s : SourcePlan)

def weightedPlan (q F R S A : PTm 1) : SourcePlan :=
  {s with scalar := leftProduct q F R S A s.scalar}

theorem weighted_fits (a : FamilyNetwork 1) (b d q F R S A : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (ok : Γ ⊢[PRAAx] s.natural.fits a b d) :
    Γ ⊢[PRAAx] (s.weightedPlan q F R S A).natural.fits a b d := by
  ipra_enter [ht] with [hp] using [subst_prime]
  have h := ok.allOpen.wk.impE ht
  exact .andI h.andE₁ (.andI (VectorJet.nat_integral _ _ hp) h.andE₂.andE₂)

theorem weighted_split (p D d F R S A : PTm 1) (Z : PTm 2)
    (hq : Γ ⊢[PRAAx] le one (pw p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (v : Γ ⊢[PRAAx] s.vectorSplits p D d F Z) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] (s.weightedPlan q F R S A).vectorSplits p D d F (leftProduct q F R S A Z) := by
  ipra_enter [ht] with [hq,hF] using [pw]
  have eq := v.allOpen.wk.impE ht
  let q' := pw (Syn.shift p) (Syn.shift d + Syn.shift d)
  have e := (monic_left q' (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A) eq).eqTrans
    (monic_scalar_right _ _ _ _ _ _ _ hq hF)
  simpa only [leftProduct,weightedPlan,q',Syn.shift,pw,subst_ap2,PTm.subst_add] using e

end SourcePlan

variable (a : FamilyNetwork 1)

/-- The projection index and denominator are chosen before the word.
No nonvanishing requirement on any entry of the source vector is needed. -/
theorem finite_of_coordinate (s : SourcePlan) (b D d F l u : PTm 1) (Z G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (hl : lt l F ∈ theory M x) (hu : le one u ∈ theory M x) (unit : neg (dvd a.p u) ∈ theory M x)
    (ok : s.natural.fits a b d ∈ theory M x)
    (v : s.vectorSplits a.p D d F Z ∈ theory M x)
    (rows : ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      agreesAt a.p (d+d) (multiply (natCode (pw a.p d))
        (multiply (clearedTarget a.p d G j) (natCode u)))
        (natCode (entry (s.rawVector a b d j F Z) l)) ∈ theory M x) :
    finiteSource a (theory M x) b D d G := by
  refine finite_of_twist a (s.atCoordinate l) b D d u G hp hu unit
    (ipra_fact [hp,ok] => s.at_fits a b d l hp ok) ?_
  intro j w
  ipra_derive [hp,hD,hl,ok,v,row := rows j w]
  exact s.raw_descent a b D d j F l (multiply (clearedTarget a.p d G j) (natCode u)) Z hp hD hl ok v row

def projectedRead (p D d F R S X A l u y Y : PTm 1) :=
  let q := pw p (d+d)
  let T := monicPower q F R S X (twistHeight D)
  let C := monicMul q F R S A (monicMul q F R S T Y)
  let z := natCode (pw p d)
  agreesAt p (d+d) (multiply z (multiply (multiply z y) (natCode u))) (natCode (entry C l))

theorem projected_read_congr {p D d F R S X A l u y Y Z : PTm 1}
    (eq : Γ ⊢[PRAAx] Y ≐ Z) (h : Γ ⊢[PRAAx] projectedRead p D d F R S X A l u y Y) :
    Γ ⊢[PRAAx] projectedRead p D d F R S X A l u y Z := by
  unfold projectedRead at h ⊢
  let q := pw p (d+d)
  have e := monic_left q F R S A (monic_left q F R S (monicPower q F R S X (twistHeight D)) eq)
  exact agree_congr (.eqRefl _) (natCode_congr (entry_congr e (.eqRefl l))) h

theorem finite_of_projection (s : SourcePlan) (b D d F R S X U A l u : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (hq : le two (pw a.p (d+d)) ∈ theory M x)
    (hF : le one F ∈ theory M x) (hR : lt R (pw (pw a.p (d+d)) F) ∈ theory M x)
    (root : (monicPower (pw a.p (d+d)) F R S X D ≐ scalarVector (pw a.p (d+d)) F a.p U) ∈ theory M x)
    (hl : lt l F ∈ theory M x) (hu : le one u ∈ theory M x) (unit : neg (dvd a.p u) ∈ theory M x)
    (ok : s.natural.fits a b d ∈ theory M x)
    (rows : ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      projectedRead a.p D d F R S X A l u (inst2 G j (var 0))
        (s.rawVector a b d j F (s.numerators a.p D d F R S X)) ∈ theory M x) :
    finiteSource a (theory M x) b D d G := by
  let q := pw a.p (d+d)
  let T := monicPower q F R S X (twistHeight D)
  let Z := s.numerators a.p D d F R S X
  let Z' := SourcePlan.leftProduct q F R S T Z
  let t := s.residualPlan a.p D d F R S X U
  refine finite_of_coordinate a (t.weightedPlan q F R S A) b D d F l u
    (SourcePlan.leftProduct q F R S A Z') G hp hD hl hu unit ?_ ?_ ?_
  · ipra_derive [hp,ok]
    exact t.weighted_fits a b d q F R S A hp (s.residual_fits a b D d F R S X U hp ok)
  · ipra_derive [hq,hF,hR,hD,root]
    exact t.weighted_split a.p D d F R S A Z' (le_trans Common.one_le_two hq) hF
      (s.numerator_split a.p D d F R S X U hq hF hR hD root)
  intro j w
  ipra_derive [hq,hF,row := rows j w]
  have pos := le_trans Common.one_le_two hq
  have inner := s.raw_product a b d j F R S T Z pos hF
  have outer := s.raw_product a b d j F R S A Z' pos hF
  have eq := (monic_left q F R S A inner).eqTrans outer
  exact agree_congr (.eqRefl _) (natCode_congr (entry_congr eq (.eqRefl _))) row

#print axioms SourcePlan.weighted_fits
#print axioms SourcePlan.weighted_split
#print axioms finite_of_coordinate
#print axioms projected_read_congr
#print axioms finite_of_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
