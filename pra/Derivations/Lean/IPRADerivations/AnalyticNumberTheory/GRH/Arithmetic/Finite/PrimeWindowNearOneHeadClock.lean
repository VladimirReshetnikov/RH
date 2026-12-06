import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneRawHead

/-! A computed precision paying all literal raw head rows together. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHeadClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (subst_radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (subst_multiplyModulus)
open GaussianNameBounds (subst_U)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrimeWindowNearOneRawHead (rowsPaid)
open RawCharacterNamedAnchorExponential (subst_data)
open RawCharacterNamedRationalPower (weightCoordinate weightData)
open RawCharacterWeightedPhaseAgreement (rowCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def demand (N a b u v D : PTm n) := rowCost N a b u v D*N

ipra_subst demand [rowCost,weightData,weightCoordinate,subst_data,subst_radiusPoint,ComplexPhase.subst_data,
  subst_U,subst_multiplyModulus,PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private def params (a b u v D : PTm n) := pairT (pairT a b) (pairT (pairT u v) D)

private def row : PTm 2 :=
  let x := var 1
  let re := fstT x
  let im := fstT (sndT x)
  demand (succ (var 0)) (fstT re) (sndT re) (fstT im) (sndT im) (sndT (sndT x))

/-- A single common dyadic precision for every row in the literal head. -/
def headPrecision (N a b u v D : PTm n) := binaryLength (ap2 (sumF row) N (params a b u v D))

ipra_subst headPrecision [params,subst_binaryLength,subst_pairT,subst_ap2]

private theorem row_at (i a b u v D : PTm n) :
    Γ ⊢[PRAAx] inst2 row i (params a b u v D) ≐ demand (succ i) a b u v D := by
  let x := params a b u v D
  have f : Γ ⊢[PRAAx] fstT x ≐ pairT a b := fst_pair _ _
  have g : Γ ⊢[PRAAx] sndT x ≐ pairT (pairT u v) D := snd_pair _ _
  have e : Γ ⊢[PRAAx] fstT (sndT x) ≐ pairT u v :=
    (congrFst g).eqTrans (fst_pair _ _)
  have A := (congrFst f).eqTrans (fst_pair a b)
  have B := (congrSnd f).eqTrans (snd_pair a b)
  have U := (congrFst e).eqTrans (fst_pair u v)
  have V := (congrSnd e).eqTrans (snd_pair u v)
  have W := (congrSnd g).eqTrans (snd_pair _ _)
  simp only [row,inst2,subst_demand,subst_fstT,subst_sndT,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (demand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl (succ i),A,B,U,V,W] using [subst_demand]

/-- Every row bound required by the logarithmic head estimate follows
at all precisions at or above the computed clock. -/
theorem precision_pays (N p a b u v D : PTm n)
    (hp : Γ ⊢[PRAAx] le (headPrecision N a b u v D) p) :
    Γ ⊢[PRAAx] rowsPaid N p a b u v D := by
  unfold rowsPaid
  ipra_enter [hi] with [hp] using [subst_headPrecision]
  let i : PTm (n+1) := var 0
  let n' := Syn.shift N
  let A := Syn.shift a
  let B := Syn.shift b
  let U := Syn.shift u
  let V := Syn.shift v
  let E := Syn.shift D
  let X := params A B U V E
  let H := ap2 (sumF row) n' X
  have e := row_at (Γ := lt i n'::Γ.map Fm.shift) i A B U V E
  have total : _ ⊢[PRAAx] le (demand (succ i) A B U V E) H :=
    le_congr e (.eqRefl H) (term_le_sum row hi)
  exact le_trans total (le_trans (binary_length_correct H).andE₁ (unit_monotone hp))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHeadClock
