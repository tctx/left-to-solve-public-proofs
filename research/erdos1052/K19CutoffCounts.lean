import K19TerminalCensus
namespace K19Middle.DirectRemaining
open K19FineTransport

theorem cutoff_counts :
    let survivors := tally Cut8.remaining
    (Cut8.remaining.length-survivors.mid,
     survivors.mid-survivors.fine.length,
     survivors.fine.length)=(1000,74,21) := by
  simp only [exact_terminals]
  decide +kernel

theorem all_distinct : (tally Cut8.remaining).fine.Nodup := by
  rw [exact_terminals]
  decide +kernel

#print axioms cutoff_counts
#print axioms all_distinct
end K19Middle.DirectRemaining
