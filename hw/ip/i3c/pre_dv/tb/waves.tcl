# waves.tcl
database -open waves.shm -default -shm
probe tb -all -depth all -memories -shm
run
finish 2
