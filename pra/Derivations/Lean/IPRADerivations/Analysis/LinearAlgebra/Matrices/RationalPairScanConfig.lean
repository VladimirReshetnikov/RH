import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScan

/-! # Store the rate parameters with the pair enumeration

Both scans use the same reader. The parameters can therefore be
chosen before the number of selected records is known. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extra : PTm 1 := sndT (sndT (sndT (sndT (sndT (var 0)))))
def config : PTm 1 := fstT extra
def values : PTm 1 := sndT extra

def parameters (M B H s z y v c x : PTm n) :=
  data M B (payload H s z y v (pairT c x))

ipra_subst parameters [Foundations.FilteredTriples.subst_data,subst_payload]

theorem config_at (M B H s z y v c x : PTm n) :
    Γ ⊢[PRAAx] inst1 config (parameters M B H s z y v c x) ≐ c := by
  simp only [inst1,config,extra,parameters,data,payload,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero]
  ipra_pair_simp

theorem values_at (M B H s z y v c x : PTm n) :
    Γ ⊢[PRAAx] inst1 values (parameters M B H s z y v c x) ≐ x := by
  simp only [inst1,values,extra,parameters,data,payload,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero]
  ipra_pair_simp

#print axioms config_at
#print axioms values_at

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
