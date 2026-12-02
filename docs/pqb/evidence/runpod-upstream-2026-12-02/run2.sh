# Re-run of the Python steps after the build, as executed on each pod (the 6-GPU pod's copy
# first waited for run.sh to finish). OPENSSL_CONF enables OpenSSL 3's legacy provider so
# pqb's lock generator can use hashlib.new('ripemd160') on Ubuntu 22.04.
export OPENSSL_CONF=/root/openssl-legacy.cnf
N=$1
rm -rf /root/out
python3 -I /root/driver.py /root/pqb /root/pqb/grinder/grind /root/out $N 45 3 400
echo DRIVER_EXIT $?
cd /root/pqb/pqb && CUDA_VISIBLE_DEVICES=0 PYTHONPATH=/root/pqb/pqb/src PQB_HOME=$(mktemp -d) PQB_GPU_GRINDER=/root/pqb/grinder/grind PQB_GPU_CANDIDATE=/root/pqb/grinder timeout 900 python3 -m unittest tests.test_gpu -v > /root/test_gpu.log 2>&1; echo TEST_GPU_EXIT $?
echo ALL_DONE
