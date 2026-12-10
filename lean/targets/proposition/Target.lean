import Mathlib

/-- The horizontal, vertical, diagonal and antidiagonal bonds of a finite grid. -/
inductive HardinA229575Edge (n k : ℕ)
  | H (i : Fin n) (j : Fin (k - 1))
  | V (i : Fin (n - 1)) (j : Fin k)
  | D (i : Fin (n - 1)) (j : Fin (k - 1))
  | A (i : Fin (n - 1)) (j : Fin (k - 1))

def hardinA229575Lo {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

def hardinA229575Hi {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

def hardinA229575Endpoint₀ {n k : ℕ} : HardinA229575Edge n k → Fin n × Fin k
  | .H i j => (i, hardinA229575Lo j)
  | .V i j => (hardinA229575Lo i, j)
  | .D i j => (hardinA229575Lo i, hardinA229575Lo j)
  | .A i j => (hardinA229575Lo i, hardinA229575Hi j)

def hardinA229575Endpoint₁ {n k : ℕ} : HardinA229575Edge n k → Fin n × Fin k
  | .H i j => (i, hardinA229575Hi j)
  | .V i j => (hardinA229575Hi i, j)
  | .D i j => (hardinA229575Hi i, hardinA229575Hi j)
  | .A i j => (hardinA229575Hi i, hardinA229575Lo j)

def hardinA229575Mono {n k : ℕ} (f : Fin n × Fin k → Fin 4)
    (e : HardinA229575Edge n k) : Prop :=
  f (hardinA229575Endpoint₀ e) = f (hardinA229575Endpoint₁ e)

def hardinA229575OneDefect {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  ∃! e : HardinA229575Edge n k, hardinA229575Mono f e

/-- Every smaller colour has appeared earlier in the flattened row-major word. -/
def hardinA229575Normal {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  ∀ (i : Fin (n * k)) (b : Fin 4), b < f (finProdFinEquiv.symm i) →
    ∃ j : Fin (n * k), j < i ∧ f (finProdFinEquiv.symm j) = b

noncomputable def hardinA229575Count (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n × Fin k → Fin 4 =>
    hardinA229575OneDefect f ∧ hardinA229575Normal f)).card

/-- The empirical recurrence in the first FORMULA line of OEIS A229575. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 7 < n →
    (hardinA229575Count n 5 : ℤ) =
      6 * (hardinA229575Count (n - 1) 5 : ℤ) -
      13 * (hardinA229575Count (n - 2) 5 : ℤ) +
      12 * (hardinA229575Count (n - 3) 5 : ℤ) -
      4 * (hardinA229575Count (n - 4) 5 : ℤ)
