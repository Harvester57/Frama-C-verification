int arr[4] = {1, 2, 3, 4};
int total(void){ int s = 0; for (int i = 0; i < (int)(sizeof arr / sizeof arr[0]); i++) s += arr[i]; return s; }
