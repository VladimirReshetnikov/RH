import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticCertificate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticConjugates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNormFactor

/-! # Norm factors in a quadratic trace order -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceFactor

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open RationalQuadratic (certificate certificate_valid normAction norm_pair norm_conjugates)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d c k : PTm n} {v : QT n}

def quadraticFactor (c d : PTm n) (v : QT n) : TraceFactor n :=
  let act := normAction (-ZT.ofNat c) (ZT.ofNat one)
  ⟨certificate c d,act v,act (QT.conj (ZT.ofNat one) v)⟩

theorem quadratic_valid (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (e : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat c) (ZT.ofNat one) v) (ZT.ofNat k)) :
    Γ ⊢[PRAAx] (quadraticFactor c d v).valid k :=
  .andI (certificate_valid disc) (.andI (norm_pair e) (norm_conjugates c v))

#print axioms quadratic_valid

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceFactor
