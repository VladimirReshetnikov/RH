import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBinomialWindow
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Slices

/-!
# Translating one coordinate of a sparse matrix polynomial

Each row (C,E) becomes N rows. In row j the coefficient is
choose(Eₖ,j)·C and exponent k is changed to j. Coefficients vanish
for j > Eₖ, so translation preserves the degree bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.Stirling (gle)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {P E s k i j l d m N : PTm n}

private def replaceBody : PTm 2 :=
  let x := var (n := 2) 1
  condVal (eqb (var 0) (fstT (sndT x))) (sndT (sndT x)) (entry (fstT x) (var 0))

def replace (E s k j : PTm n) := sequence replaceBody s (pairT E (pairT k j))
ipra_subst replace [subst_sequence]

private theorem replace_at (E k j : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (replace E s k j) i ≐ condVal (eqb i k) j (entry E i) := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [replaceBody,subst_condVal,subst_eqb,subst_entry]

theorem replace_hit (E j : PTm n) (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] entry (replace E s k j) k ≐ j :=
  (replace_at _ _ _ hk).eqTrans (condVal_one (eqb_of_eq (.eqRefl k)))

theorem replace_miss (E j : PTm n) (hi : Γ ⊢[PRAAx] lt i s) (ne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] entry (replace E s k j) i ≐ entry E i :=
  (replace_at _ _ _ hi).eqTrans (condVal_zero (eqb_of_ne ne))

def scale (E k j : PTm n) := natCode (gb (entry E k) j)
ipra_subst scale [subst_natCode,gb,gle,binom,bden,quo,Products.fact,subst_entry]

def row (m P s k i j : PTm n) :=
  let E := exponents P i
  pairT (scaleMat (scale E k j) (coefficient P i) m m) (replace E s k j)
ipra_subst row [subst_scaleMat,subst_scale,subst_exponents,subst_coefficient,subst_replace]

private def rowsBody : PTm 2 :=
  let x := fstT (var (n := 2) 1)
  let y := sndT (var (n := 2) 1)
  let N := sndT (sndT y)
  row (fstT x) (sndT x) (fstT y) (fstT (sndT y)) (quo (var 0) N) (rem (var 0) N)

def translate (m P s d N k : PTm n) :=
  sequence rowsBody (N*d) (pairT (pairT m P) (pairT s (pairT k N)))
ipra_subst translate [subst_sequence]

theorem decode (m P s k : PTm n) (hl : Γ ⊢[PRAAx] lt l (N*d)) :
    Γ ⊢[PRAAx] entry (translate m P s d N k) l ≐ row m P s k (quo l N) (rem l N) := by
  refine (sequence_decode _ hl).eqTrans ?_
  ipra_eval [rowsBody,subst_row,quo,rem]

theorem translate_at (m P s k : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (translate m P s d N k) (N*i+j) ≐ row m P s k i j := by
  have hN := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  have q := div_mod_unique_at hN (.eqRefl (N*i+j)) hj
  have b : Γ ⊢[PRAAx] lt (N*i+j) (N*d) := by ipra_le 𝔞 N*sl hi + sl hj
  refine (decode _ _ _ _ b).eqTrans ?_
  ipra_rw [q.andE₁,q.andE₂] using [subst_row]

theorem projections {C F : PTm n} (e : Γ ⊢[PRAAx] entry P i ≐ pairT C F) :
    Γ ⊢[PRAAx] coefficient P i ≐ C ⋏ exponents P i ≐ F := by
  unfold coefficient exponents
  ipra_rw [e]
  exact .andI (fst_pair _ _) (snd_pair _ _)

#print axioms replace_hit
#print axioms replace_miss
#print axioms decode
#print axioms translate_at
#print axioms projections

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation
