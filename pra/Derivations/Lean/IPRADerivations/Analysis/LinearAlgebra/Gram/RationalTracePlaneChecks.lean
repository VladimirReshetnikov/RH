import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneSizes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneVolumeBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftResidual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartRead

/-! # Certify the graph of a bounded plane section

Use the same positive minor for the volume and size tests. The
restricted equations suffice for the image and metric corrections. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane (planeAction planeBound)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {l : TraceLift n} {x : CutData n}
variable {P N s u X V L τ i M f O j t : PTm n}

theorem plane_checks (hn : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] le one M)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (fit : Γ ⊢[PRAAx] le l.m (two*x.rank*f))
    (il : Γ ⊢[PRAAx] integerRect L l.m (u*(two*f)))
    (clear : Γ ⊢[PRAAx] p.clearing ≐ x.index*l.weight)
    (term : Γ ⊢[PRAAx] x.term ≐ zero) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let U := planeAction P N p.g s u h X V
    let a := p.moving U N h
    let y := p.planeGraph l P N s u h X V L
    let c := y.recoverCorrections a (p.metric N h) (p.joint h) O j t f
    (Γ ⊢[PRAAx] x.index ≐ pw N h*i) →
    (Γ ⊢[PRAAx] x.minor ≐ pw N h*M) →
    (Γ ⊢[PRAAx] le one l.scale ⋏ pw l.scale two ≐ pw (magnitude (determinant T h)) (p.g+one)) →
    (Γ ⊢[PRAAx] planeBound P N T p.g s u h X V (τ*i) M) →
    (Γ ⊢[PRAAx] a.sizes h N zero x.minor) →
    (Γ ⊢[PRAAx] symmetric (p.joint h) j) →
    (Γ ⊢[PRAAx] y.restricted a (p.metric N h) (p.joint h) O j t f) →
    (Γ ⊢[PRAAx] y.checks x a c (p.metric N h) (p.joint h) O j t τ p.clearing N f) := by
  intro h T U a y c idx minor scale bound sizes symm restricted
  have result := plane_volume (p := p) hn fit il idx minor scale.andE₂ bound
  ipra_rcases result as ⟨cols,vol,pos⟩
  unfold TraceLift.columns at cols
  ipra_rcases cols as ⟨ix,iz,src⟩
  have tests := TraceLift.recover_lift (metrics hn field).andE₁ symm restricted
  have minorPos := le_congr (.eqRefl _) minor.eqSymm (Common.one_le_mul _ _ (pw_one_le hn h) hm)
  have norm : Γ ⊢[PRAAx] y.norm x a N f :=
    .andI (read_sizes p (.eqRefl U) term (.eqRefl _) sizes)
      (.andI minorPos (.andI scale.andE₁ (le_congr (.eqRefl _) scale.andE₂ (le_refl _))))
  exact .andI norm (.andI (.andI ix (.andI iz (.andI src tests.andE₁)))
    (.andI tests.andE₂ (.andI vol (.andI pos clear))))

#print axioms plane_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
