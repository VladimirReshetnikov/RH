import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrbitPeak
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameNorm

/-! # From forward and reverse masses to the local gauge estimate

Separate the two counting bounds from the scale comparison. In the
latter it suffices to price the dominant branch of the gauge. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open RationalMatrixFamilies (PairData)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m L Q Z A B P v t C : PTm n}

def charge (r : PairRow n) (x : Cut n) (s : SchurSum n) (m A B P v t C : PTm n) :=
  let d := pw r.N r.f*x.minor
  let cost := v*P*(A*B*(s.R*m))
  let cap := t*(C*pw x.index r.k)*s.D
  le s.forward A ⋏ le s.reverse B ⋏
  (lt d x.term ⟶ le (r.localGauge x x.term*cost) cap) ⋏
  (le x.term d ⟶ le (r.localGauge x d*cost) cap)

theorem schur_part (r : PairRow n) (x : Cut n) (s : SchurSum n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (rep : Γ ⊢[PRAAx] s.represents H m L Q Z)
    (cost : Γ ⊢[PRAAx] r.charge x s m A B P v t C) :
    Γ ⊢[PRAAx] PairData.normPart H Z m P (r.localGauge x (x.maximum r.N r.f))
      C (pw x.index r.k) t v := by
  unfold charge at cost
  ipra_rcases cost as ⟨fwd,rev,top,small⟩
  exact s.projected sh ph left right rep fwd rev
    (le_congr (by ipra_ring) (.eqRefl _) (r.peak_price x top small))

theorem schur_local (r : PairRow n) (x : Cut n) (s : SchurSum n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one r.M)
    (hn : Γ ⊢[PRAAx] le one r.N) (hx : Γ ⊢[PRAAx] le one x.minor)
    (hv : Γ ⊢[PRAAx] le one v)
    (rep : Γ ⊢[PRAAx] s.represents H m L Q Z)
    (cost : Γ ⊢[PRAAx] r.charge x s m A B P v t C) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v t C :=
  .andI (le_congr (.eqRefl _) (mul_assoc v P _).eqSymm
    (Common.one_le_mul _ _ hv (r.gauge_pos x hp hm hn hx)))
    (r.schur_part x s sh ph left right rep cost)

#print axioms schur_part
#print axioms schur_local

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
