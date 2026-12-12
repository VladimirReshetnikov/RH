import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianGridRadialRows
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Identities.GaussianNamedFiniteProductAlgebra
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Identities.GaussianNamedRepeatedProduct

/-! Pull the common width out of the Gaussian weight of each full
signed grid word. The remaining finite product uses exactly the
individual observation clocks of the original quadrature. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNamedFiniteProduct (sample body)
open GaussianNamedFiniteProductAlgebra (rowProduct sample_product)
open GaussianNamedFiniteProductFamily (rowF)
open GaussianNamedRepeatedProduct (repeatF sample_power)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at)
open TerminalSchurGaussianGridRadialRows (decaySample word_axis_at)
open TerminalSchurGaussianSignedGrid (signedTensorBody signedBody)
open TerminalSchurGaussianSignedNodes (numerator denominator)
open TerminalSchurGaussianTensorGrid (axisData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (E c d z : PTm n) := pairT E (pairT c (pairT d z))
def rowTerm (p i x : PTm n) :=
  decaySample p (numerator i (sndT (sndT (sndT x)))) (denominator (fstT x) (sndT (sndT (sndT x))))
    (fstT (sndT x)) (fstT (sndT (sndT x)))
def axisF : PR 3 := PTm.toPR (rowTerm (var 0) (var 1) (var 2))

ipra_subst data

theorem axis_at (p i E c d z : PTm n) :
    Γ ⊢[PRAAx] ap3 axisF p i (data E c d z) ≐ decaySample p (numerator i z) (denominator E z) c d := by
  have read := toPR_pairVector3_eq (Γ := Γ) (k := 3)
    (decaySample (var 0) (numerator (var 1) (var 5)) (denominator (var 2) (var 5)) (var 3) (var 4)) p i ![E,c,d,z]
  simp only [TerminalSchurGaussianGridRadialRows.subst_decaySample,TerminalSchurGaussianSignedNodes.subst_numerator,
    TerminalSchurGaussianSignedNodes.subst_denominator,Syn.subst_var] at read
  exact read

private theorem weighted_at (p i W E c d z : PTm n) :
    Γ ⊢[PRAAx] ap3 (rowProduct (rowF constantF (var 1)) axisF) p i (pairT W (data E c d z)) ≐
      qmul W (decaySample p (numerator i z) (denominator E z) c d) := by
  have left := (GaussianNamedFiniteProductFamily.row_at (Γ := Γ) constantF (var 1) p i W).eqTrans
    (constant_at p W)
  exact (GaussianNamedFiniteProductAlgebra.row_at _ _ _ _ _ _).eqTrans
    (qmul_congr left (axis_at p i E c d z))

private theorem const_sample (p D W : PTm n) :
    Γ ⊢[PRAAx] sample (rowF constantF (var 1)) p D W ≐ power W D := by
  have read : rowF constantF (var 1 : PTm 2) = repeatF constantF := by simp [rowF,repeatF,inst2]
  rw [read]
  refine (sample_power constantF p D W).eqTrans ?_
  ipra_congr (power (var 0) (var 1) : PTm 2) with [constant_at p W,.eqRefl D]

/-- The original finite box weight at one word is the unweighted
coordinate product times the same panel width in every real axis. -/
theorem weighted_word (p M a C E c d w D : PTm n) :
    let z := TerminalSchurGaussianSignedNodes.data M w a C
    let W := weight C E M
    let y := TerminalSchurGaussianSignedGrid.data M (axisData p M a C E c d)
    Γ ⊢[PRAAx] choiceProduct signedTensorBody (two*M) D w y ≐
      qmul (power W D) (sample axisF p D (data E c d z)) := by
  intro z W y
  let F := rowProduct (rowF constantF (var 1)) axisF
  let h := GaussianRationalRectangularProduct.rowBody (body F)
  let b := choiceData (two*M) w y
  let x := pairT W (data E c d z)
  have main : Γ ⊢[PRAAx] choiceProduct signedTensorBody (two*M) D w y ≐ sample F p D x := by
    refine product_congr_bounded (choiceBody signedTensorBody) h D b (pairT p x) ?_
    unfold termsEqual
    ipra_enter [_inside] using [b,x,y,W,z,subst_data,GaussianRationalTupleExpansion.subst_choiceData,
      TerminalSchurGaussianSignedGrid.subst_data,TerminalSchurGaussianTensorGrid.subst_axisData,
      TerminalSchurGaussianSignedNodes.subst_data,GaussianRationalRiemannRefinement.subst_weight]
    let sh (t : PTm n) := Syn.shift t
    let j : PTm (n+1) := var 0
    let z' := TerminalSchurGaussianSignedNodes.data (sh M) (sh w) (sh a) (sh C)
    let y' := TerminalSchurGaussianSignedGrid.data (sh M)
      (axisData (sh p) (sh M) (sh a) (sh C) (sh E) (sh c) (sh d))
    let u := data (sh E) (sh c) (sh d) z'
    let W' := weight (sh C) (sh E) (sh M)
    let Δ := lt j (sh D) :: Γ.map Fm.shift
    have first := choice_body_at (Γ := Δ) signedTensorBody (two*sh M) (sh w) y' j
    have drop (i : PTm (n+1)) : inst3 signedTensorBody j i y' = inst2 signedBody i y' := by
      simp only [TerminalSchurGaussianSignedGrid.lift,inst3,inst2,Syn.subst_subst]
      congr 1
      funext k
      fin_cases k <;> rfl
    have middle := word_axis_at (Γ := Δ) (sh p) (sh M) (sh a) (sh C) (sh E) (sh c) (sh d) (sh w) j
    rw [drop] at first
    have last := GaussianRationalRectangularProduct.row_at (Γ := Δ) (body F) (sh p) j (pairT W' u)
    have read : inst3 (body F) (sh p) j (pairT W' u) = ap3 F (sh p) j (pairT W' u) := by simp [inst3,body]
    rw [read] at last
    have final := first.eqTrans (middle.eqTrans ((weighted_at (Γ := Δ) (sh p) j W' (sh E) (sh c) (sh d) z').eqSymm.eqTrans last.eqSymm))
    rw [← GaussianRationalTupleExpansion.choice_entry]
    exact final
  exact main.eqTrans ((sample_product (rowF constantF (var 1)) axisF p D W (data E c d z)).eqTrans
    (qmul_congr (const_sample p D W) (.eqRefl _)))

#print axioms weighted_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialProduct
