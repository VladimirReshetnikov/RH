import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairScale

/-! Sum the coordinate identities against the same scalar and the same Frobenius iterate. The length of the directions is an object-language variable. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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
open HeckeColengthMonicResidueRepack (pack_residue_vector_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dotTerm (p D A R b u k : PTm n) :=
  times p D (fieldCell p D A b k) (fieldCell p D R k u)
ipra_subst dotTerm [subst_times,subst_fieldCell]

def termwise (p D e X Y i j A R b u a r m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    pairedTerm (Syn.shift p) (Syn.shift D) (Syn.shift e) (Syn.shift X) (Syn.shift Y)
      (Syn.shift i) (Syn.shift j) (var 0) ≐
    scale (Syn.shift p) (Syn.shift D) (Syn.shift a) (Syn.shift r)
      (dotTerm (Syn.shift p) (Syn.shift D) (Syn.shift A) (Syn.shift R)
        (Syn.shift b) (Syn.shift u) (var 0)))
ipra_subst termwise [Syn.subst_shift,Syn.shift_subst]

theorem termwise_at (p D e X Y i j A R b u a r m k : PTm n)
    (terms : Γ ⊢[PRAAx] termwise p D e X Y i j A R b u a r m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] pairedTerm p D e X Y i j k ≐ scale p D a r (dotTerm p D A R b u k) := by
  ipra_elim terms at k with [hk] using [termwise,subst_pairedTerm,subst_scale,subst_dotTerm]

theorem transfer (p D S e X Y i j A R b u a r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (terms : Γ ⊢[PRAAx] termwise p D e X Y i j A R b u a r m) :
    Γ ⊢[PRAAx] pairing p D e X Y i j m ≐ scale p D a r (fieldDot p D S A R m b u) := by
  ipra_induct_upto m using [subst_pairing,subst_scale,subst_fieldDot]
  · exact (pairing_zero _ _ _ _ _ _ _).eqTrans
      ((scale_zero p D a r hp hD).eqSymm.eqTrans
        (scale_congr p D a r (field_dot_zero _ _ _ _ _ _ _ hp)).eqSymm)
  · ipra_step [ih,hk] with [hp,hD,terms] using [Fermat.subst_prime,subst_pairing,subst_scale,
      subst_fieldDot,subst_termwise]
    ipra_scope k sh Δ shifting [p,D,S,e,X,Y,i,j,A,R,b,u,a,r]
    have last : Δ ⊢[PRAAx] pairedTerm p' D' e' X' Y' i' j' k ≐
        scale p' D' a' r' (dotTerm p' D' A' R' b' u' k) :=
      termwise_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms hk
    have hd : Δ ⊢[PRAAx] lt (fieldDot p' D' S' A' R' k b' u') (pw p' D') :=
      pack_residue_vector_lt _ _ _ (le_trans Common.one_le_two hp.andE₁)
    have ht : Δ ⊢[PRAAx] lt (dotTerm p' D' A' R' b' u' k) (pw p' D') :=
      WordField.bound (WordField.first_valid hp hD) _ _
    exact (pairing_next p' D' e' X' Y' i' j' k).eqTrans
      ((WordField.congr_plus p' D' ih last).eqTrans
        ((scale_add p' D' a' r' _ _ hp hD hd ht).eqSymm.eqTrans
          (scale_congr p' D' a' r' (field_dot_next p' D' S' A' R' k b' u' hp hD)).eqSymm))

theorem transfer_zero (p D S e X Y i j A R b u a r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (terms : Γ ⊢[PRAAx] termwise p D e X Y i j A R b u a r m)
    (z : Γ ⊢[PRAAx] fieldDot p D S A R m b u ≐ zero) :
    Γ ⊢[PRAAx] pairing p D e X Y i j m ≐ zero :=
  (transfer p D S e X Y i j A R b u a r m hp hD terms).eqTrans
    ((scale_congr _ _ _ _ z).eqTrans (scale_zero _ _ _ _ hp hD))

#print axioms termwise_at
#print axioms transfer
#print axioms transfer_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
