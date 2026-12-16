import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurLocal

/-! # Reuse two projected estimates at both moment scales

The main and error sums may have different coefficients, projections,
lengths, denominators and weights. Their final local bounds agree. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open RationalMatrixFamilies (PairData)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m L Q L' Q' Z F E A B A' B' P v u V U W X Y b k : PTm n}

theorem schur_split (r : PairRow n) (x : Cut n) (s e : SchurSum n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one r.M)
    (hn : Γ ⊢[PRAAx] le one r.N) (hx : Γ ⊢[PRAAx] le one x.minor)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (rep : Γ ⊢[PRAAx] s.represents H m L Q F)
    (cost : Γ ⊢[PRAAx] r.charge x s m A B P V U W)
    (left' : Γ ⊢[PRAAx] orthProjector H L' m) (right' : Γ ⊢[PRAAx] orthProjector H Q' m)
    (rep' : Γ ⊢[PRAAx] e.represents H m L' Q' E)
    (cost' : Γ ⊢[PRAAx] r.charge x e m A' B' P V U W)
    (sum : Γ ⊢[PRAAx] matEq (matAdd F E m m) Z m m)
    (pos : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] le (num 16) b) (hk : Γ ⊢[PRAAx] le (num 3) k)
    (hv : Γ ⊢[PRAAx] le one v) (hu : Γ ⊢[PRAAx] le one u)
    (price : Γ ⊢[PRAAx] le (u*X) (pw b (quo k (num 3))*(v*Y)))
    (localBound : Γ ⊢[PRAAx] le (pw (U*v) two) (pw b k*pw (V*X) two)) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b k) (W*X) ⋏
      r.localSize x H Z m P u (pw b k) (W*Y) :=
  PairData.frame_size_tests sh ph (r.gauge_pos x hp hm hn hx) pos hb hk hv hu price sum localBound
    (r.schur_part x s sh ph left right rep cost)
    (r.schur_part x e sh ph left' right' rep' cost')

#print axioms schur_split

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
