import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurMinor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurProgram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurProject

/-! # Minor bound for an operator assembled from two cutoff tables

The dimensions entering the price are the coordinate count d
and the actual rank of the projection Q. Neither common cutoff
denominator occurs in the coefficient or rank tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (Direction massBound)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (parameters)
open RationalIndependentColumns (isometries selectedRank)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixAverages (weighted)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {m b P v d U V I J a N w y D R H L Q Z : PTm n} {c F : PTm 2}

theorem minor_operator (r : PairRow n) (x : Cut n) (p : SchurSum n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (rep : Γ ⊢[PRAAx] p.represents H m L Q Z)
    (hp : Γ ⊢[PRAAx] le one P) (hn : Γ ⊢[PRAAx] le one r.N)
    (hx : Γ ⊢[PRAAx] le one x.minor) (hv : Γ ⊢[PRAAx] le one v)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N a r.f)
    (hj : Γ ⊢[PRAAx] le one x.rank)
    (even : Γ ⊢[PRAAx] r.k ≐ two*quo r.k two)
    (small : Γ ⊢[PRAAx] le x.term (pw r.N r.f*x.minor))
    (index : Γ ⊢[PRAAx] x.index ≐ I*J)
    (dim : Γ ⊢[PRAAx] le d (pw b (two*(r.k*r.f))))
    (low : Γ ⊢[PRAAx] le v (pw b (num 4*(r.k*r.f))))
    (scale : Γ ⊢[PRAAx] le (U*V*(p.R*selectedRank H Q m m)) (pw b (num 3*(r.k*r.f))*p.D))
    (direct : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d U I p.forward)
    (inverse : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d V J p.reverse) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b (r.k*r.f)) (pw r.N (r.k*r.f)*(P*d)) := by
  have hm := le_trans (pw_one_le (le_trans Common.one_le_two par.andE₁) _) par.andE₂.andE₂.andE₂.andE₁
  have charge := r.minor_charge x p P par hj even small index dim low scale direct inverse
  have cost := r.peak_price x charge.andE₂.andE₂.andE₁ charge.andE₂.andE₂.andE₂
  refine .andI (le_congr (.eqRefl _) (mul_assoc v P _).eqSymm
    (Common.one_le_mul _ _ hv (r.gauge_pos x hp hm hn hx))) ?_
  unfold localGauge at cost
  exact p.projected_rank sh ph left right rep (le_congr (by ipra_ring) (.eqRefl _) cost)

theorem minor_program (r : PairRow n) (x : Cut n) (s t : Direction n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (pos : Γ ⊢[PRAAx] le one D) (iso : Γ ⊢[PRAAx] isometries F H N m y)
    (coeff : Γ ⊢[PRAAx] SchurSum.localPrices s t c N r.f w D R)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul L (weighted c F N w y m) m m m) Q m m m) Z m m)
    (hp : Γ ⊢[PRAAx] le one P) (hn : Γ ⊢[PRAAx] le one r.N)
    (hx : Γ ⊢[PRAAx] le one x.minor) (hv : Γ ⊢[PRAAx] le one v)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N a r.f)
    (hj : Γ ⊢[PRAAx] le one x.rank)
    (even : Γ ⊢[PRAAx] r.k ≐ two*quo r.k two)
    (small : Γ ⊢[PRAAx] le x.term (pw r.N r.f*x.minor))
    (index : Γ ⊢[PRAAx] x.index ≐ I*J)
    (dim : Γ ⊢[PRAAx] le d (pw b (two*(r.k*r.f))))
    (low : Γ ⊢[PRAAx] le v (pw b (num 4*(r.k*r.f))))
    (scale : Γ ⊢[PRAAx] le (U*V*(R*selectedRank H Q m m)) (pw b (num 3*(r.k*r.f))*D))
    (direct : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d (s.den N*U) I (s.total N r.f))
    (inverse : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d (t.den N*V) J (t.total N r.f)) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b (r.k*r.f)) (pw r.N (r.k*r.f)*(P*d)) := by
  let p := SchurSum.program s t c F N r.f w y D R
  have rep : Γ ⊢[PRAAx] p.represents H m L Q Z := SchurSum.from_local s t pos iso coeff eq
  exact r.minor_operator x p sh ph left right rep hp hn hx hv par hj even small index dim low
    (s.scale t N scale) direct inverse

#print axioms minor_operator
#print axioms minor_program

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
