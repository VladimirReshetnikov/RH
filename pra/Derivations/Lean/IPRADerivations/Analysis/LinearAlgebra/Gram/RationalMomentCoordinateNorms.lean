import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRows

/-! # Retained row tests at the frame amount and divisor

Positive-rank and diagonal terms both use the original frame rate.
Only a mixed row of rank zero switches to the minor rate.
The two matrices may be bounded independently. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (mixedData sameData subst_mixedData subst_sameData)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open RationalMatrixFamilies (PairData)
open RationalMatrixFamilies.PairData (subst_matchesPair)
open private even_of_eq from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCalibration

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y H s P b k f M V C A z : PTm n}
  {X out piece left right : PTm 2} {cfg : PTm 1}

def coordinateSize (r : PairRow n) (mixed : Bool) (u : Cut n) (H Z s P b V C A : PTm n) :=
  let low := eqb r.rank zero
  let t := pw b (r.k*r.f)
  let v := if mixed then sel low (pw t (num 4)) V else V
  let a := if mixed then sel low C A else A
  r.localSize u H Z s P v t a

def coordinateSizes (p : PairRow 2) (mixed : Bool) (X out left right : PTm 2)
    (N x y H s P b k f M V C A : PTm n) :=
  p.onPair X out left right N x y k f fun r Z T =>
    let test := fun u B => r.coordinateSize mixed u (Syn.shift H) B (Syn.shift s)
      (Syn.shift P) (Syn.shift b) (Syn.shift V) (Syn.shift C) (Syn.shift A)
    r.M ≐ Syn.shift M ⋏ test r.x.cut Z ⋏ test r.y.cut T

theorem verify_coordinate_mixed (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.mixedTable N x)
    (config : Γ ⊢[PRAAx] inst1 cfg x ≐ mixedData b (k*f) M C A V)
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (sizes : Γ ⊢[PRAAx] p.coordinateSizes true X out left right N x y H s P b k f M V C A) :
    Γ ⊢[PRAAx] (p.programs cfg out piece left right).mixed.verified X H s N P (pw b (k*f)) x y := by
  unfold PairData.verified
  ipra_enter [hw] with [h,config,even] using
    [subst_matchesPair,subst_mixedTable,subst_inst1,subst_inst2,subst_mixedData]
  ipra_rcases sizes.allOpen.wk.impE hw as ⟨hk,hf,hm,l,r⟩
  ipra_rw [←hk,←hf] using [subst_matchesPair]
  refine p.mixed_match h hw (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (config.eqTrans ?_) (even_of_eq hk even) l r
  ipra_rw [hk,hf,hm] using [subst_mixedData]

theorem verify_coordinate_diagonal (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.sameTable N x z)
    (config : Γ ⊢[PRAAx] inst1 cfg x ≐ sameData (pw z k) V A)
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (sizes : Γ ⊢[PRAAx] p.coordinateSizes false X out left right N x y H s P b k f M V C A) :
    Γ ⊢[PRAAx] (p.programs cfg out piece left right).diagonal.verified X H s N P (pw b (k*f)) x y := by
  unfold PairData.verified
  ipra_enter [hw] with [h,config,even] using
    [subst_matchesPair,subst_sameTable,subst_inst1,subst_inst2,subst_sameData]
  ipra_rcases sizes.allOpen.wk.impE hw as ⟨hk,hf,_,l,r⟩
  ipra_rw [←hk,←hf] using [subst_matchesPair]
  refine p.same_match h hw (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (config.eqTrans ?_) (even_of_eq hk even) l r
  ipra_rw [hk] using [subst_sameData]

#print axioms verify_coordinate_mixed
#print axioms verify_coordinate_diagonal

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
