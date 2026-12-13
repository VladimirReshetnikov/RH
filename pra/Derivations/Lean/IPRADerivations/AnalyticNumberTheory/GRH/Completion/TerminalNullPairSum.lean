import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDotChange

/-! The twisted pairing is the finite field sum of the Frobenius image of each entry of the first row times the corresponding entry of the second row. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twist (p D x e : PTm n) := conjugate p D (firstMonicIrreducibleWord p D) x e
ipra_subst twist [subst_conjugate,subst_firstMonicIrreducibleWord]

def pairedTerm (p D e X Y i j k : PTm n) :=
  times p D (twist p D (fieldCell p D X i k) e) (fieldCell p D Y j k)
ipra_subst pairedTerm [subst_times,subst_twist,subst_fieldCell]

private def rows (p D e X Y i j : PTm n) :=
  pairT (pairT (pairT p D) e) (pairT (pairT X i) (pairT Y j))

private def addPair : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let p := fstT (fstT a)
  let D := sndT (fstT a)
  plus p D (var 1) (pairedTerm p D (sndT a) (fstT (fstT b)) (fstT (sndT b))
    (sndT (fstT b)) (sndT (sndT b)) (var 0))

def pairing (p D e X Y i j m : PTm n) := ap2 (rec2 zero addPair) m (rows p D e X Y i j)
ipra_subst pairing [rows]

theorem pairing_zero (p D e X Y i j : PTm n) :
    Γ ⊢[PRAAx] pairing p D e X Y i j zero ≐ zero := by
  refine (rec2_zero zero addPair (rows p D e X Y i j)).eqTrans ?_
  ipra_eval

theorem pairing_next (p D e X Y i j k : PTm n) :
    Γ ⊢[PRAAx] pairing p D e X Y i j (succ k) ≐
      plus p D (pairing p D e X Y i j k) (pairedTerm p D e X Y i j k) := by
  refine (rec2_succ zero addPair k (rows p D e X Y i j)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 addPair k (pairing p D e X Y i j k) (rows p D e X Y i j) ≐ _
  ipra_eval [addPair,rows,subst_plus,subst_pairedTerm]

theorem cell_bound (p D X i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (fieldCell p D X i j) (pw p D) :=
  pack_residue_vector_lt p D _ (le_trans Common.one_le_two hp.andE₁)

theorem twist_id {p D x : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lt x (pw p D)) :
    Γ ⊢[PRAAx] twist p D x zero ≐ x := by
  unfold twist conjugate
  ipra_rw [pw_zero] using [WordField.subst_power]
  exact WordField.at_one (WordField.first_valid hp hD) hx

#print axioms pairing_zero
#print axioms pairing_next
#print axioms cell_bound
#print axioms twist_id

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
