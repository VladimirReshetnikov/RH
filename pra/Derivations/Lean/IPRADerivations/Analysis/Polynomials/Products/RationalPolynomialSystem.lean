import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalResidueUpdate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Foundations.SumFlatten
import IPRADerivations.Core.EvalTactics

/-! # The rational linear system for a polynomial left inverse

For each row of Q and each coefficient slot, multiply the row by the
corresponding monomial. Reduce the entries and concatenate their
coefficient lists. These vectors are the rows of the system. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SumFlatten (decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup table_row_length)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalPolynomialProductGaussianEmbedding (product subst_product)
open RationalResidueCoordinates (coord subst_coord)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t s i j b d m k : PTm n}

def basis (d s : PTm n) := entry (identityMat (succ d)) s

def response (F m Q d t s j i : PTm n) :=
  coord F m (product (basis d s) (cell Q t j) d d) (d+d) i

private def body : PTm 3 :=
  let p := fstT (var 2)
  let q := sndT (var 2)
  let m := sndT p
  let d := sndT q
  response (fstT p) m (fstT q) d (quo (var 0) (succ d)) (rem (var 0) (succ d))
    (quo (var 1) m) (rem (var 1) m)

def system (F m Q d b k : PTm n) :=
  table body (b*succ d) (k*m) (pairT (pairT F m) (pairT Q d))

ipra_subst basis [subst_entry,subst_identityMat]
ipra_subst response [subst_coord,subst_product,subst_basis,subst_cell]
ipra_subst system [subst_table]

theorem basis_length (hs : Γ ⊢[PRAAx] lt s (succ d)) :
    Γ ⊢[PRAAx] length (basis d s) ≐ succ d :=
  table_row_length _ _ _ _ _ hs

theorem index_lt (ht : Γ ⊢[PRAAx] lt t b) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (t*m+i) (b*m) := by ipra_le sl hi + 𝔞 m * sl ht

theorem system_entry (F Q : PTm n) (ht : Γ ⊢[PRAAx] lt t b)
    (hs : Γ ⊢[PRAAx] lt s (succ d)) (hj : Γ ⊢[PRAAx] lt j k) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (system F m Q d b k) (t*succ d+s) (j*m+i) ≐ response F m Q d t s j i := by
  have x := decode (A := t) (Common.pos_of_one_le (Common.one_le_succ _)) hs
  have y := decode (A := j) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)) hi
  refine (table_lookup body _ _ _ _ _ (index_lt ht hs) (index_lt hj hi)).eqTrans ?_
  refine Prf.eqTrans (t := response F m Q d (quo (t*succ d+s) (succ d)) (rem (t*succ d+s) (succ d))
    (quo (j*m+i) m) (rem (j*m+i) m)) ?_ ?_
  · ipra_eval [body]
  · ipra_rw [x.andE₁,x.andE₂,y.andE₁,y.andE₂] using [subst_response]

#print axioms basis_length
#print axioms index_lt
#print axioms system_entry

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
