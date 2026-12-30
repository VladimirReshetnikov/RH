import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialCentralFactor
import IPRADerivations.Analysis.Polynomials.Representation.GaussianPolynomialConstantTerm

/-! # Polynomials with prescribed central amplitudes

Row i consists of N pairs indexed by j. The amplitude starts with
a(j) b(i) and the exponent starts with zero. Two arbitrary coefficient
generators give the remaining m and r coefficients in Horner order,
with input (j,(i,x)). -/

set_option autoImplicit false
set_option maxHeartbeats 1690000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_length)
open GaussianRationalHorner (qzero qmul qmul_canonical subst_qzero subst_qmul)
open GaussianRationalPolynomialBuffers (attach attach_length attach_center subst_attach
  appendZero append_length append_evaluation subst_appendZero)
open GaussianRationalSyntheticDivision (qmul_zero_right)
open GaussianRationalTranslation (evaluate_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def config (m r x : PTm n) := pairT (pairT m r) x

def amplitude (a b C : PTm 2) (m j i x : PTm n) :=
  attach (sequence C m (pairT j (pairT i x))) (qmul (inst2 a j x) (inst2 b i x))

def exponent (D : PTm 2) (r j i x : PTm n) :=
  appendZero (sequence D r (pairT j (pairT i x)))

def family (a b C D : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let s := sndT (var 1)
  let x := sndT s
  pairT (amplitude a b C (fstT (fstT s)) (var 0) i x)
    (exponent D (sndT (fstT s)) (var 0) i x)

ipra_subst config
ipra_subst amplitude [subst_attach,subst_sequence,subst_pairT,subst_qmul,subst_inst2]
ipra_subst exponent [subst_appendZero,subst_sequence,subst_pairT]

theorem family_at (a b C D : PTm 2) (m r j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (family a b C D) j (pairT i (config m r x)) ≐
      pairT (amplitude a b C m j i x) (exponent D r j i x) := by
  ipra_eval! [family,config,subst_amplitude,subst_exponent]

theorem family_shape (a b C D : PTm 2) (m r N i x : PTm n) :
    Γ ⊢[PRAAx] shape (family a b C D) m r N (pairT i (config m r x)) := by
  unfold shape
  ipra_enter [_hj] using [subst_rowShape,subst_pairT,subst_config,subst_inst2]
  ipra_scope j sh Δ
  have e := family_at (Γ := Δ) a b C D (sh m) (sh r) j (sh i) (sh x)
  have e₁ := (congrFst e).eqTrans (fst_pair _ _)
  have e₂ := (congrSnd e).eqTrans (snd_pair _ _)
  exact .andI ((congrFst e₁).eqTrans ((attach_length _ _).eqTrans (congrSucc (sequence_length _ _ _))))
    ((congrFst e₂).eqTrans ((append_length _).eqTrans (congrSucc (sequence_length _ _ _))))

theorem family_centered (a b C D : PTm 2) (m r N i x : PTm n) :
    Γ ⊢[PRAAx] centered (family a b C D) N (pairT i (config m r x)) := by
  unfold centered
  ipra_enter [_hj] using [subst_pairT,subst_config,subst_inst2]
  ipra_scope j sh Δ
  have e := family_at (Γ := Δ) a b C D (sh m) (sh r) j (sh i) (sh x)
  exact (evaluate_congr ((congrSnd e).eqTrans (snd_pair _ _)) (.eqRefl qzero)).eqTrans
    ((append_evaluation _ qzero).eqTrans (qmul_zero_right _))

theorem family_factored (a b C D : PTm 2) (m r N i x : PTm n) :
    Γ ⊢[PRAAx] factored (family a b C D) a N (pairT i (config m r x)) x (inst2 b i x) := by
  unfold factored
  ipra_enter [_hj] using [subst_pairT,subst_config,subst_inst2]
  ipra_scope j sh Δ
  have e := family_at (Γ := Δ) a b C D (sh m) (sh r) j (sh i) (sh x)
  exact (evaluate_congr ((congrFst e).eqTrans (fst_pair _ _)) (.eqRefl qzero)).eqTrans
    (attach_center _ (qmul_canonical _ _))

#print axioms family_at
#print axioms family_shape
#print axioms family_centered
#print axioms family_factored

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
