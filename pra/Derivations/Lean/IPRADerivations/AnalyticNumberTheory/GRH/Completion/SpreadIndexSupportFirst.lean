import IPRADerivations.Analysis.Polynomials.Products.RationalStoredWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSupportBasis

/-! # Bounds on the original support columns

Before the graph change, each selected support is a single column of
the stored basis. The volume correction uses just its first column,
so the other columns need no bound at this stage. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores)
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarColumnSelection (cell_congr)
open Primes (prime)
open RationalBlockMatrices (subMat subMat_at subst_subMat)
open RationalConstantMatrix (segment subst_segment stored_weight)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open TableAddress (addresses subst_addresses)
open TerminalThetaPolynomial (selected_parts)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b g B X N P c k G m r M o l i j t : PTm n}

theorem basis_column (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hl : Γ ⊢[PRAAx] le l r)
    (stored : Γ ⊢[PRAAx] stores M o (segment B X r (pred m)))
    (bound : Γ ⊢[PRAAx] integralRect p (scaleMat b B X l) X l)
    (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] tableBounds p b M m (subMat (addresses o X r) zero j X one) X one := by
  unfold tableBounds tableRowBounds
  ipra_enter [hi,hz] with [hp,hm,hl,stored,bound,hj] using [subst_prime,subst_stores,
    subst_segment,subst_integralRect,subst_scaleMat,subst_subMat,subst_addresses,
    subst_cell,subst_polynomial,RationalWeightedLocal.subst_coefficients]
  ipra_scope [i,z] sh Δ shifting [m,j,o,X,r]
  have ez := le_antisymm (Common.le_of_lt_succ hz) (zero_le _)
  have col := (subMat_at (addresses o' X' r') zero j' _ _ i z hi hz).eqTrans (cell_congr (.eqRefl _)
    (zero_add _) ((congrAdd (.eqRefl _) ez).eqTrans (add_zero _)))
  have read := stored_weight hp hm hl stored bound hi hj
  ipra_rw [col,for_index _ _ read.andE₁] using [RationalWeightedLocal.subst_coefficients,subst_polynomial]
  exact read.andE₂

theorem basis_prefix (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hl : Γ ⊢[PRAAx] le l r) (hr : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] templates p a g M m P c N G X)
    (stored : Γ ⊢[PRAAx] stores M o (segment B X r (pred m)))
    (bound : Γ ⊢[PRAAx] integralRect p (scaleMat b B X l) X l) :
    Γ ⊢[PRAAx] primaryBand p a b g M m (basisPackets P c k X r o) c N G X l := by
  unfold primaryBand primaryRow
  ipra_enter [ht,hj] with [hp,hm,hl,hr,src,stored,bound] using [subst_prime,subst_stores,
    subst_segment,subst_integralRect,subst_scaleMat,subst_basisPackets,subst_templates,
    subst_cell,subst_primaryBounds]
  ipra_specialize src at (var 1) as template with [ht] using [templates,subst_cell,subst_primaryAction]
  ipra_scope [t,j] sh Δ shifting [P,o,X,r]
  have e := selected_parts P' (addresses o' X' r') X' ht hr (lt_of_lt_of_le hj hl)
  refine .andI ?_ (action_of_template e.andE₁ e.andE₂.andE₁ template)
  ipra_rw [e.andE₂.andE₂] using [subst_tableBounds]
  exact basis_column hp hm hl stored bound hj

theorem basis_first (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one r) (hr : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] templates p a g M m P c N G X)
    (stored : Γ ⊢[PRAAx] stores M o (segment B X r (pred m)))
    (first : Γ ⊢[PRAAx] integralRect p (scaleMat b B X one) X one) :
    Γ ⊢[PRAAx] primaryBand p a b g M m (basisPackets P c k X r o) c N G X one :=
  basis_prefix hp hm hk hr src stored first

#print axioms basis_prefix
#print axioms basis_first

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
