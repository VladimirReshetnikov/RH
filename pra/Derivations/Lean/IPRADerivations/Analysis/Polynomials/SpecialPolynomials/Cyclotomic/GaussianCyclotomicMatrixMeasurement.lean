import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedRowRecovery
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianNamedCyclotomicMeasure

/-! # Polynomial measurements from inverse rows of a named matrix

For each primitive phase, identify the evaluation with one input
coordinate. The corresponding row of the left inverse then measures
it on the output. The total radius bound uses only the fixed family
of inverse rows, independently of the input vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCyclotomicMatrixMeasurement

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianGeneralPolynomialValueName (nameData subst_nameData)
open GaussianNameEquivalence (crossEquivalent subst_crossEquivalent cross_trans)
open GaussianNamedCyclotomicMeasure (valueF point subst_point identities measurements budget measurements_of_identities)
open GaussianNamedFiniteProductFamily (regularRows subst_regularRows)
open GaussianNamedLinearForm (nameF)
open GaussianNamedMatrixAction (matrix address inputs subst_matrix subst_inputs)
open GaussianNamedRowRecovery (recovers subst_recovers recover)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def samples (a : PR 3) (f : PR 2) (t q : PTm 2) (N x Y P d U z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift P)) ⟶
    let i := inst2 q (var 0) (Syn.shift Y)
    lt i (Syn.shift N) ⋏ crossEquivalent (valueF a) f
      (nameData a (Syn.shift d) (Syn.shift U) (Syn.shift z) (point (Syn.shift P) (var 0)))
      (inst2 t i (Syn.shift x)))

def rows (g h : PR 2) (u v w q : PTm 2) (N K y Y P : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift P)) ⟶
    let r := inst2 w (var 0) (Syn.shift Y)
    regularRows h v (Syn.shift K) r ⋏
      recovers g h u v (Syn.shift K) (Syn.shift N) (Syn.shift y) r (inst2 q (var 0) (Syn.shift Y)))

ipra_subst samples [Syn.shift_subst,Syn.subst_shift,phi,subst_ap2,subst_crossEquivalent,subst_nameData,subst_point]
ipra_subst rows [Syn.shift_subst,Syn.subst_shift,phi,subst_ap2,subst_regularRows,subst_recovers]

theorem evaluate (a : PR 3) (f g h : PR 2) (t u v w q : PTm 2) (N K x y Y P d U z : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (obs : Γ ⊢[PRAAx] samples a f t q N x Y P d U z)
    (inv : Γ ⊢[PRAAx] rows g h u v w q N K y Y P) :
    Γ ⊢[PRAAx] identities a (nameF f g t u) h address v w K (inputs N x y) Y P d U z := by
  unfold identities
  ipra_enter [hj] with [hf,hg] using [subst_regularRows,subst_matrix,subst_inputs,subst_nameData,
    subst_crossEquivalent,subst_point,GaussianNamedLinearForm.subst_data,phi,subst_ap2]
  ipra_scope j sh Δ shifting [N,K,x,y,Y]
  have sample := Prf.impE obs.allOpen.wk hj
  have row := Prf.impE inv.allOpen.wk hj
  exact .andI row.andE₁ (cross_trans _ _ _ _ _ _ sample.andE₂
    (recover f g h t u v N' K' x' y' (inst2 w j Y') (inst2 q j Y') hf hg row.andE₁ sample.andE₁ row.andE₂))

/-- The same bound works for any slot in the fixed finite family. -/
theorem measure (a : PR 3) (f g h : PR 2) (t u v w q b : PTm 2) (N K x y Y L i P d U z : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y) (hi : Γ ⊢[PRAAx] lt i L)
    (obs : Γ ⊢[PRAAx] samples a f t q N x (inst2 b i Y) P d U z)
    (inv : Γ ⊢[PRAAx] rows g h u v w q N K y (inst2 b i Y) P) :
    Γ ⊢[PRAAx] measurements a (nameF f g t u) h address v w K (inputs N x y) (inst2 b i Y)
      (budget h v w b K (phi P) L Y) P d U z :=
  measurements_of_identities _ _ _ _ _ _ b _ _ Y L i _ _ _ _ hi
    (evaluate a f g h t u v w q N K x y _ P d U z hf hg obs inv)

#print axioms evaluate
#print axioms measure

end LeanProofs.IPRA.Analysis.GaussianCyclotomicMatrixMeasurement
