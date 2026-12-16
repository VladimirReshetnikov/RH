import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurAssembly
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurPhases

/-! # Minor estimate by quadrature on two independent families of grids

Each side has its own list of nodes and its own estimate at every
node. The price uses the sums of these estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (sliceBounds slices)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (parameters)
open RationalIndependentColumns (isometries selectedRank)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixAverages (weighted)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {m b P v d I J a N w y D R H L Q Z : PTm n}
variable {F A B T S U V : PTm 2} {h l u z p q C E : PTm n}

theorem minor_mixture (r : PairRow n) (x : Cut n) (s : SchurSum.Samples)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (pos : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (iso : Γ ⊢[PRAAx] isometries F H N m y)
    (rows : Γ ⊢[PRAAx] s.rows A B T S N w h l u z D R E C)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul L (weighted s.code F N w y m) m m m) Q m m m) Z m m)
    (hp : Γ ⊢[PRAAx] le one P) (hn : Γ ⊢[PRAAx] le one r.N)
    (hx : Γ ⊢[PRAAx] le one x.minor) (hv : Γ ⊢[PRAAx] le one v)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N a r.f)
    (hj : Γ ⊢[PRAAx] le one x.rank)
    (even : Γ ⊢[PRAAx] r.k ≐ two*quo r.k two)
    (small : Γ ⊢[PRAAx] le x.term (pw r.N r.f*x.minor))
    (index : Γ ⊢[PRAAx] x.index ≐ I*J)
    (dim : Γ ⊢[PRAAx] le d (pw b (two*(r.k*r.f))))
    (low : Γ ⊢[PRAAx] le v (pw b (num 4*(r.k*r.f))))
    (scale : Γ ⊢[PRAAx] le (ap2 (sumF U) h p*ap2 (sumF V) l q*(R*selectedRank H Q m m))
      (pw b (num 3*(r.k*r.f))*D))
    (direct : Γ ⊢[PRAAx] sliceBounds A U N h u p r.M b x.rank r.k r.f x.minor d I)
    (inverse : Γ ⊢[PRAAx] sliceBounds B V N l z q r.M b x.rank r.k r.f x.minor d J) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b (r.k*r.f)) (pw r.N (r.k*r.f)*(P*d)) :=
  r.minor_operator x _ sh ph left right (s.represents pos he iso rows eq) hp hn hx hv par hj
    even small index dim low scale (slices direct) (slices inverse)

#print axioms minor_mixture

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
