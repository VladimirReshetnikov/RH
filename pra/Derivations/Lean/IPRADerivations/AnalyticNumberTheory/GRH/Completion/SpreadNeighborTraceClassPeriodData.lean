import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassResidueProduct

/-! Encode the two matrix programs, their period and their frame
height in one recursion state. Every merge may use the product
period or restrict immediately to a requested width. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborIntegral (integral subst_integral)
open SpreadNeighborKronecker (dyadic subst_dyadic dyadicFrame subst_dyadicFrame dyadic_gram dyadic_integral)

def store (w h C X : PTm n) := pairT (pairT w h) (pairT C X)

def period (x : PTm n) := fstT (fstT x)
def height (x : PTm n) := sndT (fstT x)
def form (x : PTm n) := fstT (sndT x)
def frame (x : PTm n) := sndT (sndT x)

def valid (x : PTm n) :=
  le one (period x) ⋏ integral (form x) (period x) ⋏
    same (form x) (gram (frame x) (height x) (period x)) (period x) (period x)

ipra_subst store
ipra_subst period
ipra_subst height
ipra_subst form
ipra_subst frame
ipra_subst valid [subst_period,subst_height,subst_form,subst_frame,subst_integral,subst_same,subst_gram]

theorem period_at (w h C X : PTm n) :
    Γ ⊢[PRAAx] period (store w h C X) ≐ w :=
  (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)

theorem height_at (w h C X : PTm n) :
    Γ ⊢[PRAAx] height (store w h C X) ≐ h :=
  (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem form_at (w h C X : PTm n) :
    Γ ⊢[PRAAx] form (store w h C X) ≐ C :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

theorem frame_at (w h C X : PTm n) :
    Γ ⊢[PRAAx] frame (store w h C X) ≐ X :=
  (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)

theorem certify {w h C X : PTm n} (pos : Γ ⊢[PRAAx] le one w)
    (u : Γ ⊢[PRAAx] integral C w) (v : Γ ⊢[PRAAx] same C (gram X h w) w w) :
    Γ ⊢[PRAAx] valid (store w h C X) := by
  unfold valid
  ipra_rw [period_at,height_at,form_at,frame_at] using [subst_integral,subst_same,subst_gram]
  exact .andI pos (.andI u v)

def seed : PTm n := store one (one*one) (dyadic one) (dyadicFrame one)
def localData (p t : PTm n) :=
  store (t*p) (periodicRows p t) (periodic p t) (periodicFrame p t)

def merge (x y w : PTm n) :=
  store w (height y*height x) (combined (form x) (form y) (period x) (period y) w)
    (paired (frame x) (frame y) (height x) (height y) (period x) (period y) w)

ipra_subst seed [subst_store,subst_dyadic,subst_dyadicFrame]
ipra_subst localData [subst_store,subst_periodicRows,subst_periodic,subst_periodicFrame]
ipra_subst merge [subst_store,subst_paired,subst_combined,subst_period,subst_height,subst_form,subst_frame]

theorem seed_valid : Γ ⊢[PRAAx] valid (seed : PTm n) :=
  certify (le_refl _) (dyadic_integral _) (dyadic_gram _)

theorem local_valid (hp : Γ ⊢[PRAAx] le one p) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] valid (localData p t) :=
  certify (le_trans hp (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ ht)))
    (periodic_integral p ht) (periodic_gram p ht)

theorem merge_valid {x y w : PTm n} (u : Γ ⊢[PRAAx] valid x) (v : Γ ⊢[PRAAx] valid y)
    (h : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] valid (merge x y w) :=
  certify h (combined_integral w u.andE₁ v.andE₁ u.andE₂.andE₁ v.andE₂.andE₁)
    (combined_gram w u.andE₁ v.andE₁ u.andE₂.andE₂ v.andE₂.andE₂)

#print axioms seed_valid
#print axioms local_valid
#print axioms merge_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
