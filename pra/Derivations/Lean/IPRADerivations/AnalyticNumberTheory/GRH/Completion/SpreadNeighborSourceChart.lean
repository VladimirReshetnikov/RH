import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceAdjoint

/-! Source criterion for the inverse chart. One fixed target trace
agreement, one source left inverse modulo p², integrality of p² G,
and the forward image suffice. The local labels and the target
coordinate basis need no inverse data. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadMatrixTrace (same)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborIntegral (coordinates lattice subst_lattice subst_integral)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborIntegralBasis (Basis shape split subst_shape)
open SpreadNeighborTraceProducts (agrees)
open SpreadNeighborPartMatrix (tests signed_rows)
open SpreadNeighborFiniteChart (entry subst_rows)
open SpreadNeighborDualChart (inverse_integral subst_evaluation)
open SpreadNeighborSourceCancellation (inverse subst_inverse act)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B : Basis} {A v : PTm 2} {N S T U E V p X G i f x y : PTm n}

theorem traced (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hb : Γ ⊢[PRAAx] shape B N (p*p) y)
    (w : Γ ⊢[PRAAx] lattice (split B A v) p i f N x y X)
    (r : Γ ⊢[PRAAx] tests B (p*p) i f N y G X) :
    Γ ⊢[PRAAx] coordinates (split B A v) p i f N x y G := by
  have u := signed_rows (le_trans Common.one_le_two (two_square hp.andE₁)) r
  refine inverse_integral (R := X) hp (.andI w ?_)
  ipra_enter [hy] with [hp,hb,u] using [Fermat.subst_prime,subst_shape,subst_rows,
    SpreadNeighborPartMatrix.subst_parts,subst_integral,subst_evaluation]
  exact entry A v hp hb u hy

theorem coordinates_of_forward (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hb : Γ ⊢[PRAAx] shape B N (p*p) y)
    (w : Γ ⊢[PRAAx] lattice (split B A v) p i f N x y X)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (g : Γ ⊢[PRAAx] scaled U S (signed (p*p) zero) N)
    (b : Γ ⊢[PRAAx] agrees B T N (p*p) i f y)
    (c : Γ ⊢[PRAAx] inverse S V E (p*p) N)
    (d : Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N (p*p)) :
    Γ ⊢[PRAAx] coordinates (split B A v) p i f N x y G := by
  have hd := le_trans Common.one_le_two (two_square hp.andE₁)
  have t := traced hp hb w (SpreadNeighborSourceAdjoint.lifted hd hb b w.andE₁ a h g)
  ipra_enter [hy] with [c,d] using [subst_inverse,SpreadNeighborRowTests.subst_scaled,
    subst_lattice,subst_integral,subst_rightMap]
  have r := t.allOpen
  simp only [Syn.shift,subst_rightMap] at r
  exact act c d (r.wk.impE hy) hy.andE₁

#print axioms coordinates_of_forward

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceChart
