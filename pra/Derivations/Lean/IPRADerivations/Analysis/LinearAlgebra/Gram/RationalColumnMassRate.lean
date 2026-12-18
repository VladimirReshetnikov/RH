import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMassBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnChain
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmSquaredCharge

/-! # Allocate a column budget using a single coordinate radius

Charge the dimension and the fixed factor together. The radius
enters twice since the final estimate is a squared length. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 12800

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardSchedule (columnCaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianColumnTransfer (same ceiling chain initial_columns)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed)
open RationalLogarithmRate (under scaled_square remaining_of_rate allowance remaining)
open RationalSupMetric (coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M m k x D q A B : PTm n} {a t c r : ZT n}

def factor (M m k q : PTm n) :=
  let W := maximum M m k
  multiply (natCode q) (multiply W W)

theorem budget (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rationalLE (maximum M m k) (radius m x))
    (bound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed x) A B)
    (ge : Γ ⊢[PRAAx] le B A) (rate : Γ ⊢[PRAAx] under A B D a)
    (size : Γ ⊢[PRAAx] under (q*(m*m)) one D t)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat k * (t + (a+a) + r + ZT.ofNat (num 4))) c) :
    Γ ⊢[PRAAx] zle (r + ZT.ofNat one) (remaining (factor M m k q) D k c) := by
  have u := maximum_bound hk h rate.andE₁.andE₂ bound
  refine remaining_of_rate hd hk (scaled_square hd u ge rate size) ?_
  ipra_zle zsl fit

theorem columns {Y S W H T C b l X : PTm n}
    (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rationalLE (maximum M m k) (radius m x))
    (bound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed x) A B)
    (ge : Γ ⊢[PRAAx] le B A) (rate : Γ ⊢[PRAAx] under A B D a)
    (size : Γ ⊢[PRAAx] under (q*(m*m)) one D t)
    (v : Γ ⊢[PRAAx] columnCaps one (entry T zero) b (entry S zero) zero
      (ceiling D (RationalSupMetric.coordinate H zero)))
    (steps : Γ ⊢[PRAAx] chain T C S W H b D l)
    (width : Γ ⊢[PRAAx] le X (entry S l)) (out : Γ ⊢[PRAAx] same Y (entry T l) b X)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat k *
      (t + (a+a) + RationalSupMetric.coordinate H l + ZT.ofNat (num 4))) c) :
    Γ ⊢[PRAAx] columnCaps one Y b X zero (allowance (factor M m k q) D k c) :=
  initial_columns hd v steps width out (budget hd hk h bound ge rate size fit)

#print axioms budget
#print axioms columns

end LeanProofs.IPRA.Analysis.RationalColumnMass
