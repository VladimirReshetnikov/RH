import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShareExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuery

/-! Keep the entire real source fixed while varying the disk point.
The second coordinate of the query carries that point, from which the
two spectral exponent programs recover exact and rounded vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialQuery

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourInitialChart (a b j)
open RHContourInitialRound (column row)
open RHContourQuery (atPoint base lift lifted column_at same shared fixed)
open RHContourShareExtension (extend)
open RHContourShortCompare (spectralPoint)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raw (W E D v : PTm n) :=
  spectralPoint (a W E D v) (b W E D v) (j W E D v)

def approx (W E D v R : PTm n) :=
  spectralPoint (column W E D v R) R (row W E D v R)

def square (b : PTm n) := b*b

ipra_subst raw
ipra_subst approx
ipra_subst square

variable (W E D R : PTm 1)

def z := raw (lift W) (lift E) (lift D) RHContourQuery.column
def B := square (b (lift W) (lift E) (lift D) RHContourQuery.column)
def rz := approx (lift W) (lift E) (lift D) RHContourQuery.column (lift R)
def rB := square (lift R)

theorem read (x v : PTm n) :
    let w := scalarAt W x
    let e := scalarAt E x
    let d := scalarAt D x
    let r := scalarAt R x
    Γ ⊢[PRAAx] RHContourInitialPrime.pair (z W E D) (B W E D) (rz W E D R) (rB R) (atPoint x v zero)
      (a w e d v) (b w e d v) (j w e d v) (column w e d v r) r (row w e d v r) := by
  intro w e d r
  let y := atPoint x v zero
  let c := scalarAt RHContourQuery.column y
  let w' := scalarAt (lift W) y
  let e' := scalarAt (lift E) y
  let d' := scalarAt (lift D) y
  let r' := scalarAt (lift R) y
  have hw := lifted (Γ := Γ) W x v zero
  have he := lifted (Γ := Γ) E x v zero
  have hd := lifted (Γ := Γ) D x v zero
  have hr := lifted (Γ := Γ) R x v zero
  have hv := column_at (Γ := Γ) x v zero
  have eq : scalarAt (z W E D) y = raw w' e' d' c := subst_raw _ _ _ _ _
  have eq' : scalarAt (rz W E D R) y = approx w' e' d' c r' := subst_approx _ _ _ _ _ _
  have den : scalarAt (B W E D) y = square (b w' e' d' c) := by
    unfold B scalarAt
    rw [subst_square,RHContourInitialChart.subst_b]
    rfl
  have den' : scalarAt (rB R) y = square r' := subst_square _ _
  unfold RHContourInitialPrime.pair
  rw [eq,den,eq',den']
  change Γ ⊢[PRAAx] raw w' e' d' c ≐ raw w e d v ⋏ square (b w' e' d' c) ≐ square (b w e d v) ⋏
    approx w' e' d' c r' ≐ approx w e d v r ⋏ square r' ≐ square r
  refine .andI ?_ (.andI ?_ (.andI ?_ (congrMul hr hr)))
  · ipra_congr (raw (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hw,he,hd,hv]
  · ipra_congr (square (b (var 0) (var 1) (var 2) (var 3)) : PTm 4) with [hw,he,hd,hv]
  · ipra_congr (approx (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hw,he,hd,hv,hr]

theorem shared_long (q d b m e L : PTm 1) (x v : PTm n) :
    let h := fixed q d b m e
    let X := lift (unit L)
    Γ ⊢[PRAAx] same (extend h X (h.source.mesh*pw two (two*(two*X))))
      (base x) (atPoint x v zero) := by
  intro h X
  have hX := (lifted (Γ := Γ) (unit L) x zero zero).eqTrans (lifted (unit L) x v zero).eqSymm
  have src := shared (Γ := Γ) q d b m e x v zero
  have hm := src.andE₁.andE₂.andE₂.andE₂.andE₁
  have H (y : PTm n) : scalarAt (h.source.mesh*pw two (two*(two*X))) y =
      scalarAt h.source.mesh y*pw two (two*(two*scalarAt X y)) := by simp [scalarAt,pw]
  refine .andI (.andI src.andE₁.andE₁ (.andI src.andE₁.andE₂.andE₁
    (.andI hX (.andI hm ?_)))) src.andE₂
  change Γ ⊢[PRAAx] scalarAt (h.source.mesh*pw two (two*(two*X))) _ ≐
    scalarAt (h.source.mesh*pw two (two*(two*X))) _
  rw [H,H]
  exact congrMul hm (congrAp2 powF (congrMul (.eqRefl _) (congrMul (.eqRefl _) hX)) (.eqRefl _))

#print axioms read
#print axioms shared_long

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialQuery
