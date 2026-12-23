import IPRADerivations.Algebra.FiniteFields.Words.Frobenius
import IPRADerivations.Algebra.FiniteSeries.WordTowerFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerMatchedJet
import IPRADerivations.Core.OrderTactics

/-! # Computed Fourier lifts for the matched theta rows

Use the computed field polynomial in the tower and the first irreducible
word in the root search. These two words agree in iPRA. The source uses
the inverse of Bk at precision 2d. Projection gives the specific root
and scale used by the theta forms at Frobenius exponent c. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open WordPacket (towerPacket subst_towerPacket towerRoot subst_towerRoot
  truncatedPacket subst_truncatedPacket projectionData tower_fourier_rows)
open LeanProofs.IPRA.Foundations.SequenceImageArray (arrayImage array_image_rows_in)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open ModularArithmetic (frameInverse subst_frameInverse primePowerInverse subst_primePowerInverse)
open MinorSubst (volume)
open TerminalModelGuard (theory maximal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The lifted coefficient matrix Pm of the matched-row comparison. -/
def towerFrameForms (p d c N D U H Q b m B k : PTm n) :=
  let R := towerPacket p (d+d) c (polynomial p c) N D U
  let Y := towerRoot p (d+d) c (polynomial p c) N D R zero H
  fourierForms (pw p (d+d)) (D*c) R zero Y H Q b m (ReducedResidues.labels H)
    (primePowerInverse p (d+d) (B*k))
ipra_subst towerFrameForms [subst_towerPacket,subst_polynomial,subst_towerRoot,subst_fourierForms,
  ReducedResidues.subst_labels,subst_primePowerInverse,pw]

/-- The target in the raw packet with the same labels and copy indexing. -/
def towerResidueForms (p c N I H Q b m B k : PTm n) :=
  let G := I*c
  let r := truncatedPacket p c (polynomial p c) N I
  let w := coeffPower p G r zero (MonicBasis.basis p G one) (pw p c)
  let Y := packedEval p G r zero w c (fieldRoot p c zero H)
  fourierForms p G r zero Y H Q b m (ReducedResidues.labels H) (frameInverse p B k)
ipra_subst towerResidueForms [subst_truncatedPacket,subst_polynomial,subst_coeffPower,MonicBasis.subst_basis,
  subst_packedEval,subst_fieldRoot,subst_fourierForms,ReducedResidues.subst_labels,subst_frameInverse,pw]

theorem tower_forms_image {p d c N D I U V H B k : PTm n} (Q b m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le two c)
    (hI : Γ ⊢[PRAAx] le one I) (cut : Γ ⊢[PRAAx] le I D)
    (width : Γ ⊢[PRAAx] le I (pw p c)) (size : Γ ⊢[PRAAx] lt (succ (D*c)) N)
    (inv :
      let q := pw p (d+d)
      let R := towerPacket p (d+d) c (polynomial p c) N D U
      Γ ⊢[PRAAx] coeffMul q (D*c) R zero U V ≐ coeffUnit q (D*c) R zero)
    (hdiv : Γ ⊢[PRAAx] dvd H (WordField.size p c))
    (hB : Γ ⊢[PRAAx] neg (dvd p B)) (hk : Γ ⊢[PRAAx] neg (dvd p k)) :
    Γ ⊢[PRAAx] arrayImage (composeBody projectBody packedEvalBody)
      (towerFrameForms p d c N D U H Q b m B k) (towerResidueForms p c N I H Q b m B k)
      (projectionData p (D*c) (I*c) (truncatedPacket p c (polynomial p c) N I) zero)
      ((b*m)*H) (Q*(b*m)) := by
  have pos := le_trans Common.one_le_two hc
  have eq := field_relation p c hp pos
  have valid : Γ ⊢[PRAAx] WordField.valid p c (polynomial p c) := by
    ipra_rw [eq] using [WordField.subst_valid]
    exact WordField.first_valid hp pos
  have hH := OrderTactics.one_le_of_mul_left
    (le_congr (.eqRefl _) (factor_of_dvd hdiv) (WordField.size_pos valid))
  exact tower_fourier_rows (k := d+d) (U := U) (V := V) zero zero Q
    (ReducedResidues.labels H) (b*m) valid eq (le_trans hd (le_add_right d d)) hc hI cut width size inv hH hdiv hB hk

/-- All rows of the computed matrix map to the forms required by
comparison_of_matched_rows with F = D*c, G₀ = I*c and μ = c. -/
theorem lifted_tower_forms {M : PRAModel} {x : M.V} {p d c N D I U V H B k : PTm 1}
    (Q b m : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x) (hc : le two c ∈ theory M x)
    (hI : le one I ∈ theory M x) (cut : le I D ∈ theory M x)
    (width : le I (pw p c) ∈ theory M x) (size : lt (succ (D*c)) N ∈ theory M x)
    (inv :
      let q := pw p (d+d)
      let R := towerPacket p (d+d) c (polynomial p c) N D U
      (coeffMul q (D*c) R zero U V ≐ coeffUnit q (D*c) R zero) ∈ theory M x)
    (hdiv : dvd H (WordField.size p c) ∈ theory M x)
    (hB : neg (dvd p B) ∈ theory M x) (hk : neg (dvd p k) ∈ theory M x) :
    liftedForms (composeBody projectBody packedEvalBody) (theory M x)
      (projectionData p (D*c) (I*c) (truncatedPacket p c (polynomial p c) N I) zero)
      (volume Q b m) (towerResidueForms p c N I H Q b m B k) ((b*m)*H)
      (towerFrameForms p d c N D U H Q b m B k) := by
  unfold liftedForms
  refine array_image_rows_in (composeBody projectBody packedEvalBody) (d := Q*(b*m))
    (maximal M x) ?_ ?_
  · dsimp only at inv
    ipra_derive [hp,hd,hc,hI,cut,width,size,inv,hdiv,hB,hk]
    exact tower_forms_image Q b m hp hd hc hI cut width size inv hdiv hB hk
  · ipra_derive []
    exact le_congr (.eqRefl _) (mul_assoc Q b m) (le_refl _)

#print axioms tower_forms_image
#print axioms lifted_tower_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
