import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingDiagonalOrder
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergy
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeights

/-! # Real diagonal bounds for grouped Jacobi representatives

Columns assigned to a common group have identical energy lists,
including the padding. A bound on the product for each decoded
filling therefore gives a Loewner bound on the entire diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingOccupancy (assigned)
open GaussianMatrixEnergy (realified)
open GaussianScalarListedDiagonal (realList subst_realList)
open RationalGaussianEmbedding (axis_congr embed_axis)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (identityMat)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open TerminalFillingProductAction (subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A E W d M y r N R : PTm n} {g : PTm 2}

theorem real_energyList (T m : PTm n) (hr : Γ ⊢[PRAAx] le r N) :
    Γ ⊢[PRAAx] realList (energyList T m r N) r := by
  unfold realList
  ipra_enter [hi] with [hr] using [subst_energyList,subst_entry]
  exact axis_congr (energyList_at _ _ _ (lt_of_lt_of_le hi hr)).eqSymm (embed_axis _)

theorem real_energyLists (A : PTm n) (hn : Γ ⊢[PRAAx] dimensions D d N) :
    Γ ⊢[PRAAx] realLists D (energyLists D A d N) d := by
  unfold realLists
  ipra_enter [hk] with [hn] using [subst_dimensions,subst_energyLists,subst_entry,subst_dimension]
  ipra_scope k sh Δ shifting [D,A,N]
  ipra_rw [energyLists_at D' A' N' hk] using [subst_realList]
  exact real_energyList _ _ (dimension_le hn hk)

theorem operator_energy_le (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (b : Γ ⊢[PRAAx] groupedUpper g D (energyLists E W M N) d M y R) :
    Γ ⊢[PRAAx]
      let m := retainedFillingCount D d
      loewnerLe (realified (operator D (diagonals D (energyLists D A d N) d) d) m m)
        (scaleMat R (identityMat (m*two)) (m*two) (m*two)) (m*two) :=
  operator_grouped_le hd (real_energyLists _ hn) (assigned_energyLists N a h) b

theorem operator_representative_energy_le {Q : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (b : Γ ⊢[PRAAx] groupedUpper g D (energyLists E (representatives E W M Q) M N) d M y R) :
    Γ ⊢[PRAAx]
      let m := retainedFillingCount D d
      let U := representatives D A d Q
      loewnerLe (realified (operator D (diagonals D (energyLists D U d N) d) d) m m)
        (scaleMat R (identityMat (m*two)) (m*two) (m*two)) (m*two) :=
  operator_energy_le hd hn (assigned_representatives Q a h) h b

#print axioms real_energyList
#print axioms real_energyLists
#print axioms operator_energy_le
#print axioms operator_representative_energy_le

end LeanProofs.IPRA.Analysis.GaussianFillingAction
