import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRefinementAverage

/-! # Recovering invariant columns from orbit representatives

If every row of the representative projection agrees with a
group action at that row, it fixes all invariant columns. The
reader itself need not commute with any of the actions. -/

set_option autoImplicit false
set_option maxHeartbeats 412000
set_option maxRecDepth 14300

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra


open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q : PTm 2} {N x y V S m d W k : PTm n}

theorem orbitRepresentatives.recover (hn : Γ ⊢[PRAAx] le one N)
    (act : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (rep : Γ ⊢[PRAAx] orbitRepresentatives U N x V S m d)
    (fix : Γ ⊢[PRAAx] fixesColumns U N x W m k) :
    Γ ⊢[PRAAx] matEq W (matMul V (matMul S W d m k) m d k) m k := by
  have avg := fixedColumns_avg hn fix
  have project := averageReader_right act rep
  exact ipra_chain matEq_trans [matEq_symm avg,
    matEq_symm (matMul_congr_left W m m k project),matMul_replace_right V m (matMul_replace_right S d avg)]

#print axioms orbitRepresentatives.recover

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
