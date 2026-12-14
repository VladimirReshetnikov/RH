import IPRADerivations.Algebra.FiniteSeries.LogEuler
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.DegreeClass

/-! # Transfer logarithmic derivative equations through coefficient maps

Both the Euler operator and projection onto a degree class are
degree weights. Respect for natural scalars suffices for these
operators. The product in the logarithmic equation also uses the
coefficient homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_word_euler (f : PTm 2) (Q F q J x d L A : PTm n)
    (scal : Γ ⊢[PRAAx] homNatScale f Q F q J x) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (wordEuler Q F d L A) ≐
      wordEuler q J d L (jetMap f (wordLength d L) x A) :=
  jet_map_degree_weights f (var 0) Q F q J x d L A zero scal

theorem jet_map_degree_class (f : PTm 2) (Q F q J x d L m a A : PTm n)
    (scal : Γ ⊢[PRAAx] homNatScale f Q F q J x) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (degreeClass Q F d L m a A) ≐
      degreeClass q J d L m a (jetMap f (wordLength d L) x A) :=
  jet_map_degree_weights f degreeClassWeight Q F q J x d L A (pairT m a) scal

theorem jet_map_log_euler (f : PTm 2) (Q F R S q J r t x d L A U : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q F R S q J r t x)
    (scal : Γ ⊢[PRAAx] homNatScale f Q F q J x)
    (row : Γ ⊢[PRAAx] logEuler Q F R S d L A U) :
    let N := wordLength d L
    Γ ⊢[PRAAx] logEuler q J r t d L (jetMap f N x A) (jetMap f N x U) := by
  refine (jet_map_word_euler f _ _ _ _ _ _ _ _ scal).eqSymm.eqTrans ?_
  exact (jet_map_congr f _ _ row).eqTrans (jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ hom)

#print axioms jet_map_word_euler
#print axioms jet_map_degree_class
#print axioms jet_map_log_euler

end LeanProofs.IPRA.Algebra.FiniteSeries
