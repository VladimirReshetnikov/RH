import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystem

/-! # Assemble the polynomials corresponding to one row of weights -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_dot_congr scalar_dot_succ)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalGaussianEmbedding (embed embed_congr subst_embed)
open RationalPolynomialBuffersGaussianEmbedding (zeros subst_zeros)
open RationalResidueCoordinates (coord subst_coord accumulate subst_accumulate insert subst_insert update)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t s i j b d m k r M : PTm n}

private def initial : PTm 1 := zeros (succ (sndT (sndT (var 0))))

private def step : PTm 3 :=
  let p := fstT (var 2)
  let q := sndT (var 2)
  let d := sndT q
  insert (var 1) (basis d (var 0))
    (cell (fstT p) (sndT p) (fstT q*succ d+var 0)) d

def expansion (X r t d s : PTm n) :=
  ap2 (rec2 initial step) s (pairT (pairT X r) (pairT t d))

ipra_subst expansion

theorem expansion_zero (X r t d : PTm n) :
    Γ ⊢[PRAAx] expansion X r t d zero ≐ zeros (succ d) := by
  refine (rec2_zero initial step _).eqTrans ?_
  ipra_eval [initial]

theorem expansion_succ (X r t d s : PTm n) :
    Γ ⊢[PRAAx] expansion X r t d (succ s) ≐
      insert (expansion X r t d s) (basis d s) (cell X r (t*succ d+s)) d := by
  refine (rec2_succ initial step _ _).eqTrans ?_
  unfold expansion
  ipra_eval [step]

def partialValue (F m X r Q d t j i A s : PTm n) :=
  embed (coord F m (accumulate A (expansion X r t d s) (cell Q t j) d) (d+d) i)

def partialSum (F m X M r Q d b k j i h : PTm n) :=
  scalarDot (matrix X M (b*succ d)) (matrix (system F m Q d b k) (b*succ d) (k*m))
    h r (j*m+i)

ipra_subst partialValue [subst_embed,subst_coord,subst_accumulate,subst_expansion,subst_cell]
ipra_subst partialSum [subst_scalarDot,subst_matrix,subst_system]

theorem partial_zero (F X r Q d t j A : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] partialValue F m X r Q d t j i A zero ≐ embed (coord F m A (d+d) i) := by
  unfold partialValue
  ipra_rw [expansion_zero] using [subst_embed,subst_coord,subst_accumulate]
  exact RationalResidueCoordinates.empty _ _ _ _ hm hi

theorem partial_step (F X Q A : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) (hr : Γ ⊢[PRAAx] lt r M)
    (ht : Γ ⊢[PRAAx] lt t b) (hj : Γ ⊢[PRAAx] lt j k) (hs : Γ ⊢[PRAAx] lt s (succ d))
    (h : Γ ⊢[PRAAx] partialValue F m X r Q d t j i A s ≐
      partialSum F m X M r Q d b k j i (t*succ d+s)) :
    Γ ⊢[PRAAx] partialValue F m X r Q d t j i A (succ s) ≐
      partialSum F m X M r Q d b k j i (t*succ d+succ s) := by
  have hx := matrix_lookup X M (b*succ d) r _ hr (index_lt ht hs)
  have hy := matrix_lookup (system F m Q d b k) (b*succ d) (k*m) _ _ (index_lt ht hs) (index_lt hj hi)
  have e := hy.eqTrans (embed_congr (system_entry F Q ht hs hj hi))
  have u := update F A (expansion X r t d s) (cell Q t j) (cell X r (t*succ d+s))
    hm hi (basis_length hs)
  have v := scalar_dot_succ (matrix X M (b*succ d)) (matrix (system F m Q d b k) (b*succ d) (k*m))
    (t*succ d+s) r (j*m+i) (Γ := Γ)
  unfold partialValue
  ipra_rw [expansion_succ X r t d s,add_succ (t*succ d) s] using
    [subst_embed,subst_coord,subst_accumulate,subst_partialSum]
  exact u.eqTrans ((qadd_congr h (qmul_congr hx.eqSymm e.eqSymm)).eqTrans v.eqSymm)

#print axioms expansion_succ
#print axioms partial_zero
#print axioms partial_step

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
