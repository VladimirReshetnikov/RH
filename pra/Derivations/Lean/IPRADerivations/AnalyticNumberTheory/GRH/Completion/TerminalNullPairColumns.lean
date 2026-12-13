import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrobeniusOpposite

/-! Use the selected opposite row in each term of the pairing. The two incident orientations require different powers and give the same conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack (packResidueVector pack_residue_vector_lt)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open WordField (plus subst_plus conjugate subst_conjugate)
open Primes (prime)
open WordField (valid subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightFactor (p D Vs T E m L : PTm n) :=
  rightTable p D (opposites Vs m L) T E m L
ipra_subst rightFactor [subst_rightTable,subst_opposites]

variable (p D S e X V g h m i j Vs T E L u : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
  (hj : Γ ⊢[PRAAx] lt j h) (hh : Γ ⊢[PRAAx] h ≐ one)
  (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] entry Vs u ≐ V) (he : Γ ⊢[PRAAx] entry E u ≐ e)
include hp hD hj hh hu hv he

theorem source_terms (src : Γ ⊢[PRAAx] entry T u ≐ zero) :
    Γ ⊢[PRAAx] termwise p D e X (matrix p D S g V h h m) i j X
      (rightFactor p D Vs T E m L) i u (fieldCell p D g j zero) e m := by
  unfold termwise
  ipra_enter [hk] with [hp,hD,hj,hh,hu,hv,he,src] using [Fermat.subst_prime,subst_pairedTerm,
    subst_matrix,subst_scale,subst_dotTerm,subst_rightFactor,subst_fieldCell,subst_entry]
  ipra_scope k sh Δ shifting [p,D,S,e,X,V,g,h,m,i,j,Vs,T,E,L,u]
  have read := source_opposites p' D' Vs' T' E' m' L' k u' V' hp hD hk hu src hv
  ipra_rw [he] at read using [subst_frobRoot]
  exact source_term e' hp hD (cell_bound p' D' X' i' k hp) (cell_bound p' D' V' zero k hp)
    (cell_bound p' D' g' j' zero hp) (singleton p' D' S' g' V' h' m' j' k hp hD hj hk hh) read

theorem partner_terms (dst : Γ ⊢[PRAAx] neg (entry T u ≐ zero)) :
    Γ ⊢[PRAAx] termwise p D e (matrix p D S g V h h m) X j i X
      (rightFactor p D Vs T E m L) i u (twist p D (fieldCell p D g j zero) e) zero m := by
  unfold termwise
  ipra_enter [hk] with [hp,hD,hj,hh,hu,hv,he,dst] using [Fermat.subst_prime,subst_pairedTerm,
    subst_matrix,subst_scale,subst_dotTerm,subst_rightFactor,subst_twist,subst_fieldCell,subst_entry]
  ipra_scope k sh Δ shifting [p,D,S,e,X,V,g,h,m,i,j,Vs,T,E,L,u]
  have read := partner_opposites p' D' Vs' T' E' m' L' k u' V' hp hD hk hu dst hv
  ipra_rw [he] at read using [subst_conjugate]
  exact partner_term e' hp hD (cell_bound p' D' V' zero k hp) (cell_bound p' D' X' i' k hp)
    (cell_bound p' D' g' j' zero hp) (singleton p' D' S' g' V' h' m' j' k hp hD hj hk hh) read

#print axioms source_terms
#print axioms partner_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
