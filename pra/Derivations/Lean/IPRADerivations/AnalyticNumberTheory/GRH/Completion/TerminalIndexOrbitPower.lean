import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitClosure

/-! Construct the lattice and its companion action from the local
generator. The last power is the only one that needs a minor test,
since the earlier powers are the successive basis vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalPrimeValuation (nonzero ratio subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalIndexedAction (action)
open TerminalIndexedOrbit (basis vector subst_basis subst_vector)
open TerminalIndexedRelation (relation point)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lattice (p F G m : PTm n) := basis p (rows F m) G m one zero zero zero
def last (p F G m : PTm n) := target (vector p (rows F m) G m one zero zero zero m) m
def polynomial (p F G m : PTm n) := digits (lattice p F G m) (last p F G m) m
def root (p F G m : PTm n) := iterate (rows F m) G m (ratio p zero zero) one

ipra_subst lattice [subst_basis,subst_rows]
ipra_subst last [subst_target,subst_vector,subst_rows]
ipra_subst polynomial [subst_digits,subst_lattice,subst_last]
ipra_subst root

theorem monic (p F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (lattice p F G m) m)) :
    Γ ⊢[PRAAx] relation p (rows F m) G m one zero zero zero (polynomial p F G m) := by
  unfold relation
  ipra_enter [hi] with [hp,hn] using [Fermat.subst_prime,subst_nonzero,
    subst_determinant,subst_lattice,subst_rows,subst_polynomial,TerminalIndexedRelation.subst_point]
  ipra_scope i sh Δ shifting [p,F,G,m]
  exact solved_at p' (lattice p' F' G' m') (vector p' (rows F' m') G' m' one zero zero zero m')
    m' i hp hn hi

theorem generator (p F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (lattice p F G m) m))
    (h : Γ ⊢[PRAAx] minors p (lattice p F G m) (last p F G m) m) :
    Γ ⊢[PRAAx] coefficients p (polynomial p F G m) m ⋏
      shifts (action (rows F m) (root p F G m) m) (polynomial p F G m) (lattice p F G m) m := by
  have a := TerminalIndexedRelation.action p (rows F m) G m one zero zero zero (polynomial p F G m)
    hp (sequence_length _ _ _) (shaped _ _) (monic p F G m hp hn)
  exact .andI (digits_integral p (lattice p F G m) (last p F G m) m hp hn h) a

#print axioms monic
#print axioms generator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
