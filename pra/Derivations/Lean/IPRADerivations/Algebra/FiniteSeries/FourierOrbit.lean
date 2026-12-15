import IPRADerivations.Algebra.FiniteSeries.MapOrbitProduct
import IPRADerivations.Algebra.FiniteSeries.MapMatrixRows
import IPRADerivations.Algebra.FiniteSeries.MapFourier
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.JetEvaluation

/-! # A family of factors on the Fourier orbit

For each point Z, use row one with generator Z in a fixed copy.
Evaluate a truncated series Y on this form. The construction commutes
with coefficient homomorphisms respecting the scale and the units
used to encode the variables. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fourierFactorData (q F R S d L t m K a w c Y : PTm n) :=
  pairT (productData q F R S d L) (pairT (productData t m K a w c) Y)
omit [Coefficients] in
ipra_subst fourierFactorData [subst_productData]

def fourierArgument (q F R S d L t m K a w c Z : PTm n) :=
  let A := fourierTable q F R S t m Z K a
  networkForm q F R S d L (copyMatrix q F t m w A) (w*one+c)
omit [Coefficients] in
ipra_subst fourierArgument [subst_networkForm,subst_fourierTable,subst_copyMatrix]

def fourierFactor : PTm 2 :=
  let x := fstT (var 1)
  let y := fstT (sndT (var 1))
  let q := fstT (fstT (fstT x))
  let F := sndT (fstT (fstT x))
  let R := fstT (sndT (fstT x))
  let S := sndT (sndT (fstT x))
  let d := fstT (sndT x)
  let L := sndT (sndT x)
  let tm := fstT (fstT y)
  let ka := sndT (fstT y)
  let wc := sndT y
  let U := fourierArgument q F R S d L (fstT tm) (sndT tm) (fstT ka) (sndT ka)
    (fstT wc) (sndT wc) (var 0)
  evalJet q F R S d (wordLength d L) U (sndT (sndT (var 1)))

theorem fourier_factor_at (q F R S d L t m K a w c Y Z : PTm n) :
    Γ ⊢[PRAAx] inst2 fourierFactor Z (fourierFactorData q F R S d L t m K a w c Y) ≐
      evalJet q F R S d (wordLength d L) (fourierArgument q F R S d L t m K a w c Z) Y := by
  ipra_eval [fourierFactor,fourierFactorData,productData,subst_evalJet,subst_fourierArgument,subst_wordLength]

theorem map_fourier_argument (φ : PTm 2) (q F R S p J r s x d L t m K a b w c Z : PTm n)
    (src : Γ ⊢[PRAAx] coeffUnit q F zero zero ≐ coeffUnit q F R S)
    (dst : Γ ⊢[PRAAx] coeffUnit p J zero zero ≐ coeffUnit p J r s)
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S p J r s x)
    (scal : Γ ⊢[PRAAx] homScale φ q F p J x a b)
    (hm : Γ ⊢[PRAAx] le two m) (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w)) :
    Γ ⊢[PRAAx] jetMap φ (wordLength d L) x (fourierArgument q F R S d L t m K a w c Z) ≐
      fourierArgument p J r s d L t m K b w c (inst2 φ Z x) := by
  have hi := (copy_index m w one c hm hc).andE₁
  refine map_matrix_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst hom ?_
  ipra_enter [hu] with [hom,scal,hi,hL] using
    [subst_coeffHom,subst_homScale,subst_entry,subst_inst2,subst_copyMatrix,subst_fourierTable]
  exact map_fourier_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal hi (le_trans hu hL)

theorem map_fourier_factor (φ : PTm 2) (q F R S p J r s x d L t m K a b w c Y U : PTm n)
    (src : Γ ⊢[PRAAx] coeffUnit q F zero zero ≐ coeffUnit q F R S)
    (dst : Γ ⊢[PRAAx] coeffUnit p J zero zero ≐ coeffUnit p J r s)
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S p J r s x)
    (scal : Γ ⊢[PRAAx] homScale φ q F p J x a b)
    (hm : Γ ⊢[PRAAx] le two m) (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w))
    (table : Γ ⊢[PRAAx] jetMap φ (succ d) x Y ≐ U) :
    Γ ⊢[PRAAx] mapFactor φ fourierFactor fourierFactor (wordLength d L) x
      (fourierFactorData q F R S d L t m K a w c Y)
      (fourierFactorData p J r s d L t m K b w c U) := by
  unfold mapFactor
  ipra_enter with [src,dst,hom,scal,hm,hc,hL,table] using
    [subst_coeffHom,subst_homScale,subst_coeffUnit,subst_fourierFactorData,subst_wordLength,subst_jetMap]
  refine (jet_map_congr _ _ _ (fourier_factor_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_map_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine Prf.eqTrans ?_ (fourier_factor_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  exact eval_jet_congr _ _ _ _ _ _
    (map_fourier_argument _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst hom scal hm hc hL) table

#print axioms fourier_factor_at
#print axioms map_fourier_argument
#print axioms map_fourier_factor

end LeanProofs.IPRA.Algebra.FiniteSeries
