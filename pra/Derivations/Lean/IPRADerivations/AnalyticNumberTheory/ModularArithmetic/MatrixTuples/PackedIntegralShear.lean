import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearRealization
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedCharts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPatchIsometry

/-! # Integral isometries realizing a packed shear label

One packed word and its label determine a rational basis change
on the ambient lattice. Both the changed form and its isometry
are integer matrices. At p the form retains its marking and the
action has the prescribed right factor. All data away from p
use the same level d. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIndependentColumns (complement)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMatrixValuation (modAt eqAt)
open RationalMetricTraceInequalities (isMetricIsometry)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e A K L m b B C D U R z P Q V W M H G d : PTm n}

theorem frameMove_isometry (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] neg (dvd p d))
    (ig : Γ ⊢[PRAAx] integerRect G M M) (ih : Γ ⊢[PRAAx] integerRect H M M)
    (sym : Γ ⊢[PRAAx] matEq (GaussianRationalRowIndependence.transpose G M M) G M M)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G H M)
    (frame : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (move : Γ ⊢[PRAAx] frameMove p a m b (monus m b) K B C D U R z)
    (charts : Γ ⊢[PRAAx] pairedCharts p (a+(a+one)) G P Q V W M m)
    (j : Γ ⊢[PRAAx] chartAction p (a+(a+one)) H K P Q M m)
    (l : Γ ⊢[PRAAx] chartAction p (a+(a+one)) H L V W M m)
    (wl : Γ ⊢[PRAAx] wellFormedRect L m m) :
    let r := monus m b
    let X := pairedLift (pw p (a+one)) M m b r P Q V W B U z
    let Y := pairedLift p M m b r P Q V W B U R
    let N := patchMove p a one d X M
    let G' := metricGram G (complement N M) M M
    let H' := movedAction H N M
    Γ ⊢[PRAAx] integerRect G' M M ⋏ integerRect H' M M ⋏ isMetricIsometry G' H' M ⋏
      modAt p one G' G M M ⋏ modAt p one H' (matMul H (RationalRadicalConjugacy.shear Y M) M M M) M M := by
  have parts := frame
  dsimp only [shearFrame] at parts
  ipra_obtain ⟨_,_,f,ik,corner,_⟩ := parts
  have pair := pairedCharts.actions hp charts ig ih (eqAt hp iso) ik wl j l
  have act := frameMove_realize hp hd ih frame move pair.andE₁ pair.andE₂ charts.andE₁ j l
  have localStep := frameMove_effect hp ik f corner move
  dsimp only [shearEffect] at localStep
  ipra_obtain ⟨ix,_,sq,_⟩ := localStep
  have form := pairedCharts.form one d hp charts ig sym ix sq
  have full := disjointCharts.paired_square_zero hp charts.andE₁ ix sq
  have exactIso := patchMove_isometry p a one d full iso
  dsimp only [pairedLift,pairedMap] at form exactIso act ⊢
  exact ipra_and [form.andE₁,act.andE₁,exactIso,form.andE₂,act.andE₂]

#print axioms frameMove_isometry

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
