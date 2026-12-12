-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229575

open D5.S3.StatisticalMechanics.Potts.KingDefects

private def toKingEdge {n k : ℕ} : HardinA229575Edge n k ≃ KingGrid.Edge n k where
  toFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  invFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private theorem mono_iff {n k : ℕ} (f : Fin n × Fin k → Fin 4)
    (e : HardinA229575Edge n k) :
    hardinA229575Mono f e ↔ KingGrid.mono f (toKingEdge e) := by
  cases e <;> rfl

private theorem oneDefect_iff {n k : ℕ} (f : Fin n × Fin k → Fin 4) :
    hardinA229575OneDefect f ↔ KingGrid.OneDefect f := by
  rw [hardinA229575OneDefect, KingGrid.oneDefect_iff]
  constructor
  · rintro ⟨e, he, unique⟩
    refine ⟨toKingEdge e, (mono_iff f e).mp he, ?_⟩
    intro d hd
    obtain ⟨a, rfl⟩ := (toKingEdge (n := n) (k := k)).surjective d
    exact congrArg toKingEdge (unique a ((mono_iff f a).mpr hd))
  · rintro ⟨e, he, unique⟩
    obtain ⟨a, rfl⟩ := (toKingEdge (n := n) (k := k)).surjective e
    refine ⟨a, (mono_iff f a).mpr he, ?_⟩
    intro b hb
    exact toKingEdge.injective (unique (toKingEdge b) ((mono_iff f b).mp hb))

private theorem count_eq (n k : ℕ) : hardinA229575Count n k = KingGrid.T n k := by
  classical
  have normal_iff (f : Fin n × Fin k → Fin 4) :
      hardinA229575Normal f ↔ KingGrid.normal f := Iff.rfl
  unfold hardinA229575Count KingGrid.T
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter, oneDefect_iff, normal_iff]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  simpa only [count_eq] using HardinA229575.result n hn
