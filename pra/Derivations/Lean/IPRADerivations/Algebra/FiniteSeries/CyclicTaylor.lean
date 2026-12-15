import IPRADerivations.Algebra.FiniteSeries.CyclicPowerTrace
import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.MatrixTaylorOrder
import IPRADerivations.Algebra.FiniteSeries.TaylorMoments
import IPRADerivations.Algebra.FiniteSeries.TaylorTrace
import IPRADerivations.Algebra.FiniteSeries.SumStrides

/-! # Programs for the base powers and the forms of a fixed copy -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients MonicCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def traceData (q D B T d L t m K a w c : PTm n) :=
  tripleData q D B T d L (pairT t m) (pairT (pairT K a) (pairT w c))
omit [Coefficients] in
ipra_subst traceData [subst_tripleData]

def tracePowerBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let e := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  let b := fstT z
  let k := fstT (sndT z)
  let y := sndT (sndT z)
  tracedPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT e) (sndT e)
    (fstT b) (sndT b) (fstT k) (sndT k) (fstT y) (sndT y) (var 0)

theorem trace_power_at (q D B T d L t m K a w c j : PTm n) :
    Γ ⊢[PRAAx] inst2 tracePowerBody j (traceData q D B T d L t m K a w c) ≐
      tracedPower q D B T d L t m K a w c j := by
  ipra_eval [tracePowerBody,traceData,tripleData,subst_tracedPower]

def copyFormBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let e := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  let y := sndT z
  networkForm (fstT u) (sndT u) (fstT v) (sndT v) (fstT e) (sndT e) (fstT z)
    (fstT y * var 0 + sndT y)

theorem copy_form_at (q F R S d L P w c h : PTm n) :
    Γ ⊢[PRAAx] inst2 copyFormBody h (tripleData q F R S d L P (pairT w c)) ≐
      networkForm q F R S d L P (w*h+c) := by
  ipra_eval [copyFormBody,tripleData,subst_networkForm]

theorem copied_power_cells (q F R S Z d L t m K a w c j V : PTm n) :
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let x := tripleData q F R S d L P (pairT w c)
    let z := taylorData q F R S (wordLength d L) x V
    Γ ⊢[PRAAx] copiedPowers (powerCell copyFormBody) q F R S Z d L t m K a w c j (pairT j z) := by
  dsimp only
  unfold copiedPowers
  ipra_enter [_hh] using [subst_taylorData,subst_wordLength,subst_tripleData,
    subst_copyMatrix,subst_fourierTable]
  refine (power_cell_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact jet_power_congr _ _ _ _ _ (copy_form_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)

#print axioms trace_power_at
#print axioms copy_form_at
#print axioms copied_power_cells

def tracedTaylor (u : PTm 2) (q D B T d L t m K a w c U : PTm n) :=
  momentSum u tracePowerBody q D B T (wordLength d L) (succ d) (traceData q D B T d L t m K a w c) U
omit [Coefficients] in
ipra_subst tracedTaylor [subst_momentSum,subst_wordLength,subst_traceData]

theorem cyclic_taylor [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (g u : PTm 2) (q D B T F R S Z d L t m K a w c y U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (hom : Γ ⊢[PRAAx] coeffHom g q D B T q F R S y)
    (sca : Γ ⊢[PRAAx] homNatScale g q D q F y) :
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let v := matrixTaylorBody (coeffChain u g)
    let b := tripleData q F R S d L P (pairT U y)
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (tracedTaylor u q D B T d L t m K a w c U) ≐
      jetSum (strideCell v) q F (wordLength d L) m (pairT c (pairT w b)) := by
  dsimp only
  refine taylor_trace g u (coeffChain u g) tracePowerBody copyFormBody
    (strideCell (matrixTaylorBody (coeffChain u g))) q D B T q F R S y (wordLength d L) m (succ d) U
    (pairT U y) (traceData q D B T d L t m K a w c)
    (tripleData q F R S d L (copyMatrix q F t m w (fourierTable q F R S t m Z K a)) (pairT w c))
    _ (le_trans Common.one_le_two hq) hom ?_ ?_ ?_
  · ipra_enter [_hj]
    exact (coeff_chain_at _ _ _ _ _).eqSymm
  · ipra_enter [hj] with [hq,hF,hR,hm,hL,hc,hz,hom,sca] using
      [subst_wordLength,subst_traceData,subst_tripleData,subst_copyMatrix,subst_fourierTable,
       subst_coeffHom,subst_homNatScale,subst_separatedPowers,pw]
    ipra_scope j sh Δ shifting [q,D,B,T,F,R,S,Z,d,L,t,m,K,a,w,c,y,U]
    refine (jet_map_congr g _ _ (trace_power_at _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    exact cyclic_descent g (powerCell copyFormBody) q' D' B' T' F' R' S' Z' d' L' t' m' K' a' w' c'
      j y' _ hq hF hR hm hL hc hz hom sca (copied_power_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pairT U' y'))
  · ipra_enter [_hh] using [subst_wordLength,subst_tripleData,subst_copyMatrix,subst_fourierTable]
    refine (stride_cell_at _ _ _ _ _).eqTrans ((matrix_taylor_body_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
    ipra_rw [copy_form_at] using [subst_taylorAt]

#print axioms cyclic_taylor

end LeanProofs.IPRA.Algebra.FiniteSeries
