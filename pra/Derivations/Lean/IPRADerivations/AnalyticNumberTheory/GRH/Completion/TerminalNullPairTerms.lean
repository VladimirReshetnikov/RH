import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairTransfer

/-! The two scalar identities at a single coordinate. On the source side Frobenius cancels the root, and on the partner side it acts on the singleton scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1430000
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

variable {p D x y a z w : PTm n}

theorem source_term (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lt x (pw p D)) (hy : Γ ⊢[PRAAx] lt y (pw p D))
    (ha : Γ ⊢[PRAAx] lt a (pw p D)) (single : Γ ⊢[PRAAx] z ≐ times p D a y)
    (root : Γ ⊢[PRAAx] w ≐ frobRoot p D (firstMonicIrreducibleWord p D) y e) :
    Γ ⊢[PRAAx] times p D (twist p D x e) z ≐ scale p D a e (times p D x w) := by
  have ok := WordField.first_valid hp hD
  have tx := frob_lt ok x e
  refine (times_congr p D (.eqRefl _) single).eqTrans ?_
  refine (WordField.assoc ok tx ha hy).eqSymm.eqTrans ?_
  refine (times_congr p D (WordField.comm ok _ _) (.eqRefl y)).eqTrans ?_
  refine (WordField.assoc ok ha tx hy).eqTrans ?_
  refine (times_congr p D (.eqRefl a) (frob_mul_root ok hx hy e).eqSymm).eqTrans ?_
  exact scale_congr p D a e (times_congr p D (.eqRefl x) root.eqSymm)

theorem partner_term (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lt x (pw p D)) (hy : Γ ⊢[PRAAx] lt y (pw p D))
    (ha : Γ ⊢[PRAAx] lt a (pw p D)) (single : Γ ⊢[PRAAx] z ≐ times p D a x)
    (image : Γ ⊢[PRAAx] w ≐ twist p D x e) :
    Γ ⊢[PRAAx] times p D (twist p D z e) y ≐
      scale p D (twist p D a e) zero (times p D y w) := by
  have ok := WordField.first_valid hp hD
  have e₁ : Γ ⊢[PRAAx] twist p D z e ≐ times p D (twist p D a e) (twist p D x e) := by
    ipra_rw [single] using [subst_twist]
    exact frob_mul ok ha hx e
  refine (times_congr p D e₁ (.eqRefl y)).eqTrans ?_
  refine (WordField.assoc ok (frob_lt ok a e) (frob_lt ok x e) hy).eqTrans ?_
  refine times_congr p D (.eqRefl _) ((WordField.comm ok _ _).eqTrans ?_)
  exact (times_congr p D (.eqRefl y) image.eqSymm).eqTrans
    (twist_id hp hD (WordField.bound ok _ _)).eqSymm

#print axioms source_term
#print axioms partner_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
